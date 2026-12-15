{-# LANGUAGE LambdaCase #-}

{- |
Module      : Dependent.Plugin.GoI.Translate
Description : Validate logical GHC Core terms and translate them to FProg
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Compile-time validator and translator from GHC Core expressions into
"Data.GPU.INet.Compile.FProg" for Geometry of Interaction and Lafont
Interaction Net execution.

Enforces strict membership in the pure, total logical subset:

* Rejects @IO@, @State#@, @RealWorld@, and side-effecting primops.
* Rejects partial error calls (@error@, @undefined@, @patError@, etc.) and
  any referenced binding with GHC @VerdictNotTotal@.
* Rejects unsafe @UnivCo@ casts (zero-@UnivCo@ invariant).
* Rejects unsupported primitive types (@Float#@, @Double#@, @Addr#@, etc.).
* Preserves non-recursive @let@ bindings as @FLet@ (Lafont @DUP@ optimal
  sharing) and lifts local/top-level recursive bindings into closed @FRef@
  definitions.
-}
module Dependent.Plugin.GoI.Translate (
    GoIPluginOpts (..),
    defaultGoIPluginOpts,
    parseGoIPluginOpts,
    translateCoreFunctionToFProg,
) where

import Control.Monad (forM, unless, when)
import Data.GPU.GoI.Core (GoIMode (..), superoptFProg)
import Data.GPU.INet.Compile (FExpr (..), FOp (..), FProg (..))
import Data.List (isPrefixOf)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Word (Word32, Word64)

import GHC.Core.Predicate (isDictId)
import GHC.Core.TyCo.Rep (Coercion (..), Type (..))
import GHC.Plugins hiding ((<>))
import GHC.Types.Unique (getKey)

{- Note [Compile-Time Core Validation and Zero-UnivCo Guarantee]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
`Dependent.Plugin.GoI` runs at the start of `installCoreToDos`, before the
simplifier can inline user `let`-sharing (`let f1 x = f0 (f0 x)`) or rewrite
recursion into opaque worker-wrappers.

Every offloaded function is translated into a self-contained `FProg` and
serialized into a static string literal passed to `Dependent.GoI.runCompiledGoI`
or `Dependent.GoI.runCompiledGoIBatch`. Because the spliced call preserves the
exact polymorphic type arguments `@a @b` and `GoICodec` dictionaries without
introducing any `Cast`, the rewritten Core passes `-dcore-lint` with zero
`UnivCo`s. Any `UnivCo` found inside the offloaded function itself is rejected
at compile time.
-}

--------------------------------------------------------------------------------
-- Plugin Options
--------------------------------------------------------------------------------

-- | Compile-time configuration parsed from @-fplugin-opt=Dependent.Plugin.GoI:...@.
data GoIPluginOpts = GoIPluginOpts
    { gpoMode :: !GoIMode
    -- ^ Lowering mode ('Primops' by default; @pure@ rejects hardware Word32/Int primops).
    , gpoSuperopt :: !Bool
    -- ^ Apply compile-time linear beta/eta/pair contraction before serializing.
    , gpoTrace :: !Bool
    -- ^ Print compile-time offload diagnostics to stderr.
    }
    deriving (Eq, Show)

-- | Default plugin options: 'Primops' mode, @superopt = False@, @trace = False@.
defaultGoIPluginOpts :: GoIPluginOpts
defaultGoIPluginOpts =
    GoIPluginOpts
        { gpoMode = Primops
        , gpoSuperopt = False
        , gpoTrace = False
        }

-- | Parse @-fplugin-opt=Dependent.Plugin.GoI:<opt>@ command-line flags.
parseGoIPluginOpts :: [CommandLineOption] -> Either String GoIPluginOpts
parseGoIPluginOpts = foldl' step (Right defaultGoIPluginOpts)
  where
    step (Left err) _ = Left err
    step (Right o) opt = case opt of
        "primops" -> Right o{gpoMode = Primops}
        "pure" -> Right o{gpoMode = Pure}
        "superopt" -> Right o{gpoSuperopt = True}
        "no-superopt" -> Right o{gpoSuperopt = False}
        "trace" -> Right o{gpoTrace = True}
        other ->
            Left
                ( "unknown plugin option '"
                    ++ other
                    ++ "' (expected: primops, pure, superopt, no-superopt, trace)"
                )

--------------------------------------------------------------------------------
-- Pure Scott Encoding Helpers (Matching Data.GPU.GoI.Core & MicroHs)
--------------------------------------------------------------------------------

scottFalse :: FExpr
scottFalse = FLam "$bf" (FLam "$bt" (FVar "$bf"))

scottTrue :: FExpr
scottTrue = FLam "$bf" (FLam "$bt" (FVar "$bt"))

scottZero :: FExpr
scottZero = FLam "$nz" (FLam "$ns" (FVar "$nz"))

scottSucc :: FExpr -> FExpr
scottSucc n = FLam "$nz" (FLam "$ns" (FApp (FVar "$ns") n))

scottNil :: FExpr
scottNil = FLam "$ln" (FLam "$lc" (FVar "$ln"))

scottCons :: FExpr -> FExpr -> FExpr
scottCons h t = FLam "$ln" (FLam "$lc" (FApp (FApp (FVar "$lc") h) t))

scottLeaf :: FExpr -> FExpr
scottLeaf x = FLam "$tl" (FLam "$tn" (FApp (FVar "$tl") x))

scottNode :: FExpr -> FExpr -> FExpr
scottNode l r = FLam "$tl" (FLam "$tn" (FApp (FApp (FVar "$tn") l) r))

--------------------------------------------------------------------------------
-- Validation: Zero UnivCo, Purity, Totality, and Supported Types
--------------------------------------------------------------------------------

coContainsUnivCo :: Coercion -> Bool
coContainsUnivCo = \case
    UnivCo{} -> True
    Refl _ -> False
    GRefl _ _ mc -> mcoHas mc
    TyConAppCo _ _ cs -> any coContainsUnivCo cs
    AppCo c1 c2 -> coContainsUnivCo c1 || coContainsUnivCo c2
    TermAppCo _ c -> coContainsUnivCo c
    DepFunCo _ _ _ mc c -> mcoHas mc || coContainsUnivCo c
    ForAllCo _ _ _ c1 mc c2 -> coContainsUnivCo c1 || mcoHas mc || coContainsUnivCo c2
    FunCo _ _ _ c1 c2 c3 c4 ->
        coContainsUnivCo c1 || coContainsUnivCo c2 || coContainsUnivCo c3 || coContainsUnivCo c4
    CoVarCo _ -> False
    HoleCo _ -> False
    AxiomCo _ cs -> any coContainsUnivCo cs
    SymCo c -> coContainsUnivCo c
    TransCo c1 c2 -> coContainsUnivCo c1 || coContainsUnivCo c2
    SelCo _ c -> coContainsUnivCo c
    LRCo _ c -> coContainsUnivCo c
    InstCo c1 c2 -> coContainsUnivCo c1 || coContainsUnivCo c2
    KindCo c -> coContainsUnivCo c
    SubCo c -> coContainsUnivCo c
  where
    mcoHas MRefl = False
    mcoHas (MCo c) = coContainsUnivCo c

forbiddenOccNames :: Set.Set String
forbiddenOccNames =
    Set.fromList
        [ "error"
        , "errorWithoutStackTrace"
        , "undefined"
        , "patError"
        , "irrefutPatError"
        , "recSelError"
        , "recConError"
        , "recUpdError"
        , "absentError"
        , "noMethodBindingError"
        , "nonExhaustiveGuardsError"
        , "typeError"
        , "divZeroError"
        , "overflowError"
        , "underflowError"
        , "ratioZeroDenomError"
        , "throw"
        , "throwIO"
        , "raise#"
        , "raiseIO#"
        , "runRW#"
        , "unsafePerformIO"
        , "unsafeDupablePerformIO"
        , "unsafeInterleaveIO"
        , "unsafeCoerce"
        , "unsafeCoerce#"
        , "trace"
        , "traceShow"
        ]

forbiddenTyConNames :: Set.Set String
forbiddenTyConNames =
    Set.fromList
        [ "IO"
        , "State#"
        , "RealWorld"
        , "Float"
        , "Float#"
        , "Double"
        , "Double#"
        , "Addr#"
        , "ByteArray#"
        , "MutableByteArray#"
        , "MVar"
        , "IORef"
        , "ST"
        ]

checkTypeSupported :: GoIPluginOpts -> Type -> Either String ()
checkTypeSupported opts ty = go ty
  where
    go (TyConApp tc args) = do
        let nm = occNameString (getOccName tc)
        when (Set.member nm forbiddenTyConNames) $
            Left ("unsupported or effectful type in offloaded GoI function: " ++ nm)
        when (gpoMode opts == Pure && nm `elem` ["Word32", "Word32#", "Int", "Int#", "Word", "Word#"]) $
            Left ("hardware numeric type '" ++ nm ++ "' is rejected under pure mode (-fplugin-opt=Dependent.Plugin.GoI:pure)")
        mapM_ go args
    go (AppTy a b) = go a >> go b
    go (FunTy _ _ _ a b) = go a >> go b
    go (ForAllTy _ _ b) = go b
    go (CastTy t co) = do
        when (coContainsUnivCo co) $
            Left "unsafe UnivCo found in type cast of offloaded GoI function"
        go t
    go _ = Right ()

checkIdTotalityAndPurity :: Id -> Either String ()
checkIdTotalityAndPurity v = do
    let occ = occNameString (getOccName v)
    when (Set.member occ forbiddenOccNames) $
        Left ("partial or impure operation rejected at compile time: " ++ occ)
    case totalityInfo (idInfo v) of
        TotalityFun (VerdictNotTotal reason culprit) ->
            Left
                ( "non-total binding rejected at compile time: "
                    ++ occ
                    ++ " ("
                    ++ showSDocUnsafe (ppr (VerdictNotTotal reason culprit))
                    ++ ")"
                )
        _ -> Right ()

--------------------------------------------------------------------------------
-- Translation State Monad
--------------------------------------------------------------------------------

uKey :: (Uniquable a) => a -> Word64
uKey = getKey . getUnique

data TransState = TransState
    { tsFresh :: !Int
    , tsDefs :: ![(String, FExpr)]
    , tsVisited :: !(Map.Map Word64 String)
    }

type TransM a = TransState -> Either String (a, TransState)

pureT :: a -> TransM a
pureT x st = Right (x, st)

failT :: String -> TransM a
failT errMsg _ = Left errMsg

bindT :: TransM a -> (a -> TransM b) -> TransM b
bindT m k st = case m st of
    Left err -> Left err
    Right (a, st1) -> k a st1

fmapT :: (a -> b) -> TransM a -> TransM b
fmapT f m st = case m st of
    Left err -> Left err
    Right (a, st1) -> Right (f a, st1)

mapMT :: (a -> TransM b) -> [a] -> TransM [b]
mapMT _ [] = pureT []
mapMT f (x : xs) =
    bindT (f x) $ \y ->
        bindT (mapMT f xs) $ \ys ->
            pureT (y : ys)

freshIdent :: String -> TransM String
freshIdent pfx st =
    let i = tsFresh st
     in Right (pfx ++ "_" ++ show i, st{tsFresh = i + 1})

addDefT :: String -> FExpr -> TransM ()
addDefT nm rhs st = Right ((), st{tsDefs = tsDefs st ++ [(nm, rhs)]})

idVarName :: Id -> String
idVarName v =
    let raw = occNameString (getOccName v)
        clean = [c | c <- raw, c /= ' ' && c /= '(' && c /= ')' && c /= '\n' && c /= ':']
        base = if null clean then "v" else clean
     in base ++ "_" ++ show (getKey (getUnique v))

--------------------------------------------------------------------------------
-- Core -> FExpr Translator
--------------------------------------------------------------------------------

-- | Context mapping in-scope local value variables and module top-level bindings.
data TransCtx = TransCtx
    { tcOpts :: !GoIPluginOpts
    , tcTopBinds :: !(IdEnv CoreExpr)
    , tcLocalVars :: !(Map.Map Word64 FExpr)
    }

stripTicks :: CoreExpr -> CoreExpr
stripTicks (Tick _ e) = stripTicks e
stripTicks e = e

isDictArg :: CoreExpr -> Bool
isDictArg (Var v) = isDictId v || ("$" `isPrefixOf` occNameString (getOccName v) && isDictTy (idType v))
isDictArg e = isDictTy (exprType e)

stripNonValArgs :: [CoreExpr] -> [CoreExpr]
stripNonValArgs = filter (\a -> not (isTypeArg a) && not (isCoArg a) && not (isDictArg a))

isDictTy :: Type -> Bool
isDictTy ty =
    case splitTyConApp_maybe ty of
        Just (tc, _) -> isClassTyCon tc
        Nothing -> False

requirePrimops :: TransCtx -> String -> TransM ()
requirePrimops ctx what =
    if gpoMode (tcOpts ctx) == Pure
        then failT ("pure mode (-fplugin-opt=Dependent.Plugin.GoI:pure) rejects hardware numeric construct: " ++ what)
        else pureT ()

-- | Recognize GHC Integer / Int / Word32 literal expressions.
matchLitWord32 :: CoreExpr -> Maybe Word32
matchLitWord32 e0 = case stripTicks e0 of
    Lit (LitNumber _ n) -> Just (fromIntegral n)
    App f a -> case stripTicks f of
        Var v ->
            let occ = occNameString (getOccName v)
             in case occ of
                    "IS" -> matchLitWord32 a
                    "W32#" -> matchLitWord32 a
                    "I#" -> matchLitWord32 a
                    "W#" -> matchLitWord32 a
                    "wordToWord32#" -> matchLitWord32 a
                    "intToWord32#" -> matchLitWord32 a
                    "int2Word#" -> matchLitWord32 a
                    "word2Int#" -> matchLitWord32 a
                    _ -> matchFromInteger (collectArgs (App f a))
        _ -> matchFromInteger (collectArgs (App f a))
    _ -> Nothing
  where
    matchFromInteger (Var hd, args) =
        let occ = occNameString (getOccName hd)
            vargs = stripNonValArgs args
         in case (occ, vargs) of
                ("fromInteger", [x]) -> matchLitWord32 x
                ("fromIntegral", [x]) -> matchLitWord32 x
                ("negate", [x]) -> negate <$> matchLitWord32 x
                _ -> Nothing
    matchFromInteger _ = Nothing

-- | Extract the underlying numeric condition if an expression is a boolean comparison @FIf cond True False@.
peepholeBoolCond :: FExpr -> Maybe FExpr
peepholeBoolCond (FIf c t f)
    | t == scottTrue && f == scottFalse = Just c
peepholeBoolCond _ = Nothing

boolFromCond :: FExpr -> FExpr
boolFromCond c = FIf c scottTrue scottFalse

negBoolFromCond :: FExpr -> FExpr
negBoolFromCond c = FIf c scottFalse scottTrue

-- | Translate a known GHC primop, Num/Bits/Eq/Ord method, or data constructor application.
tryKnownHead :: TransCtx -> Id -> [CoreExpr] -> Maybe (TransM FExpr)
tryKnownHead ctx v rawArgs =
    let occ = occNameString (getOccName v)
        valArgs = stripNonValArgs rawArgs
        binOp op = case valArgs of
            [a, b] -> Just $
                bindT (requirePrimops ctx occ) $ \_ ->
                    bindT (transExpr ctx a) $ \a' ->
                        bindT (transExpr ctx b) $ \b' ->
                            pureT (FOp2 op a' b')
            _ -> Nothing
        cmpBool mk = case valArgs of
            [a, b] -> Just $
                bindT (requirePrimops ctx occ) $ \_ ->
                    bindT (transExpr ctx a) $ \a' ->
                        bindT (transExpr ctx b) $ \b' ->
                            pureT (mk a' b')
            _ -> Nothing
     in case occ of
            -- Transparent unboxed numeric wrappers / coercions
            "W32#" -> unaryTransparent valArgs
            "I#" -> unaryTransparent valArgs
            "W#" -> unaryTransparent valArgs
            "IS" -> unaryTransparent valArgs
            "wordToWord32#" -> unaryTransparent valArgs
            "word32ToWord#" -> unaryTransparent valArgs
            "intToWord32#" -> unaryTransparent valArgs
            "word32ToInt#" -> unaryTransparent valArgs
            "int2Word#" -> unaryTransparent valArgs
            "word2Int#" -> unaryTransparent valArgs
            "fromInteger" -> unaryTransparent valArgs
            "fromIntegral" -> unaryTransparent valArgs
            "id" -> unaryTransparent valArgs
            "$" -> case valArgs of
                [f, a] -> Just $
                    bindT (transExpr ctx f) $ \f' ->
                        bindT (transExpr ctx a) $ \a' ->
                            pureT (FApp f' a')
                _ -> Nothing
            "." -> case valArgs of
                [f, g] -> Just $
                    bindT (transExpr ctx f) $ \f' ->
                        bindT (transExpr ctx g) $ \g' ->
                            bindT (freshIdent "comp") $ \x ->
                                pureT (FLam x (FApp f' (FApp g' (FVar x))))
                [f, g, x] -> Just $
                    bindT (transExpr ctx f) $ \f' ->
                        bindT (transExpr ctx g) $ \g' ->
                            bindT (transExpr ctx x) $ \x' ->
                                pureT (FApp f' (FApp g' x'))
                _ -> Nothing
            -- Arithmetic & bitwise operators (boxed class methods and unboxed primops)
            "+" -> binOp FAdd
            "plusWord32#" -> binOp FAdd
            "+#" -> binOp FAdd
            "plusWord#" -> binOp FAdd
            "-" -> binOp FSub
            "subWord32#" -> binOp FSub
            "-#" -> binOp FSub
            "minusWord#" -> binOp FSub
            "*" -> binOp FMul
            "timesWord32#" -> binOp FMul
            "*#" -> binOp FMul
            "timesWord#" -> binOp FMul
            "negate" -> case valArgs of
                [a] -> Just $
                    bindT (requirePrimops ctx "negate") $ \_ ->
                        bindT (transExpr ctx a) $ \a' ->
                            pureT (FOp2 FSub (FNum 0) a')
                _ -> Nothing
            "xor" -> binOp FXor
            "xorWord32#" -> binOp FXor
            "xorI#" -> binOp FXor
            "xor#" -> binOp FXor
            ".&." -> binOp FAnd
            "andWord32#" -> binOp FAnd
            "andI#" -> binOp FAnd
            "and#" -> binOp FAnd
            ".|." -> binOp FOr
            "orWord32#" -> binOp FOr
            "orI#" -> binOp FOr
            "or#" -> binOp FOr
            "shiftR" -> binOp FShr
            "uncheckedShiftRLWord32#" -> binOp FShr
            "uncheckedIShiftRL#" -> binOp FShr
            "shiftL" -> binOp FShl
            "uncheckedShiftLWord32#" -> binOp FShl
            "uncheckedIShiftL#" -> binOp FShl
            "min" -> binOp FMin
            "max" -> binOp FMax
            -- Unboxed comparisons returning 0/1 Int#
            "ltWord32#" -> binOp FLt
            "<#" -> binOp FLt
            "ltWord#" -> binOp FLt
            "eqWord32#" -> binOp FEq
            "==#" -> binOp FEq
            "eqWord#" -> binOp FEq
            "gtWord32#" -> case valArgs of
                [a, b] -> Just $
                    bindT (requirePrimops ctx occ) $ \_ ->
                        bindT (transExpr ctx a) $ \a' ->
                            bindT (transExpr ctx b) $ \b' ->
                                pureT (FOp2 FLt b' a')
                _ -> Nothing
            ">#" -> case valArgs of
                [a, b] -> Just $
                    bindT (requirePrimops ctx occ) $ \_ ->
                        bindT (transExpr ctx a) $ \a' ->
                            bindT (transExpr ctx b) $ \b' ->
                                pureT (FOp2 FLt b' a')
                _ -> Nothing
            "isTrue#" -> case valArgs of
                [c] -> Just $
                    bindT (requirePrimops ctx "isTrue#") $ \_ ->
                        bindT (transExpr ctx c) $ \c' ->
                            pureT (boolFromCond c')
                _ -> Nothing
            -- Boxed Eq/Ord comparisons returning Scott Bool
            "==" -> cmpBool (\a b -> boolFromCond (FOp2 FEq a b))
            "/=" -> cmpBool (\a b -> negBoolFromCond (FOp2 FEq a b))
            "<" -> cmpBool (\a b -> boolFromCond (FOp2 FLt a b))
            ">" -> cmpBool (\a b -> boolFromCond (FOp2 FLt b a))
            "<=" -> cmpBool (\a b -> negBoolFromCond (FOp2 FLt b a))
            ">=" -> cmpBool (\a b -> negBoolFromCond (FOp2 FLt a b))
            -- Pure Scott Bool operations
            "False" | null valArgs -> Just (pureT scottFalse)
            "True" | null valArgs -> Just (pureT scottTrue)
            "not" -> case valArgs of
                [b] -> Just $
                    bindT (transExpr ctx b) $ \b' ->
                        pureT (FApp (FApp b' scottTrue) scottFalse)
                _ -> Nothing
            "&&" -> case valArgs of
                [a, b] -> Just $
                    bindT (transExpr ctx a) $ \a' ->
                        bindT (transExpr ctx b) $ \b' ->
                            pureT (FApp (FApp a' scottFalse) b')
                _ -> Nothing
            "||" -> case valArgs of
                [a, b] -> Just $
                    bindT (transExpr ctx a) $ \a' ->
                        bindT (transExpr ctx b) $ \b' ->
                            pureT (FApp (FApp a' b') scottTrue)
                _ -> Nothing
            -- Pure Scott Nat constructors
            "Zero" | null valArgs -> Just (pureT scottZero)
            "Succ" -> case valArgs of
                [n] -> Just (fmapT scottSucc (transExpr ctx n))
                [] -> Just (pureT (FLam "$n" (scottSucc (FVar "$n"))))
                _ -> Nothing
            -- Native CON Pair constructors & projections
            "(,)" -> case valArgs of
                [a, b] -> Just $
                    bindT (transExpr ctx a) $ \a' ->
                        bindT (transExpr ctx b) $ \b' ->
                            pureT (FPair a' b')
                [] -> Just (pureT (FLam "$p1" (FLam "$p2" (FPair (FVar "$p1") (FVar "$p2")))))
                _ -> Nothing
            "fst" -> case valArgs of
                [p] -> Just $
                    bindT (transExpr ctx p) $ \p' ->
                        bindT (freshIdent "pa") $ \pa ->
                            bindT (freshIdent "pb") $ \pb ->
                                pureT (FLetPair pa pb p' (FVar pa))
                _ -> Nothing
            "snd" -> case valArgs of
                [p] -> Just $
                    bindT (transExpr ctx p) $ \p' ->
                        bindT (freshIdent "pa") $ \pa ->
                            bindT (freshIdent "pb") $ \pb ->
                                pureT (FLetPair pa pb p' (FVar pb))
                _ -> Nothing
            -- Pure Scott List constructors
            "[]" | null valArgs -> Just (pureT scottNil)
            ":" -> case valArgs of
                [h, t] -> Just $
                    bindT (transExpr ctx h) $ \h' ->
                        bindT (transExpr ctx t) $ \t' ->
                            pureT (scottCons h' t')
                [] -> Just (pureT (FLam "$lh" (FLam "$lt" (scottCons (FVar "$lh") (FVar "$lt")))))
                _ -> Nothing
            -- Pure Scott GoITree constructors
            "GLeaf" -> case valArgs of
                [x] -> Just (fmapT scottLeaf (transExpr ctx x))
                [] -> Just (pureT (FLam "$tx" (scottLeaf (FVar "$tx"))))
                _ -> Nothing
            "GNode" -> case valArgs of
                [l, r] -> Just $
                    bindT (transExpr ctx l) $ \l' ->
                        bindT (transExpr ctx r) $ \r' ->
                            pureT (scottNode l' r')
                [] -> Just (pureT (FLam "$tl" (FLam "$tr" (scottNode (FVar "$tl") (FVar "$tr")))))
                _ -> Nothing
            _ -> Nothing
  where
    unaryTransparent [x] = Just $
        bindT (requirePrimops ctx (occNameString (getOccName v))) $ \_ ->
            transExpr ctx x
    unaryTransparent _ = Nothing

transVar :: TransCtx -> Id -> TransM FExpr
transVar ctx v = do
    case checkIdTotalityAndPurity v of
        Left err -> failT err
        Right () -> case checkTypeSupported (tcOpts ctx) (idType v) of
            Left err -> failT err
            Right () ->
                case Map.lookup (uKey v) (tcLocalVars ctx) of
                    Just expr -> pureT expr
                    Nothing ->
                        case tryKnownHead ctx v [] of
                            Just m -> m
                            Nothing -> transGlobalOrTopDef ctx v

transGlobalOrTopDef :: TransCtx -> Id -> TransM FExpr
transGlobalOrTopDef ctx v st0 =
    let u = uKey v
     in case Map.lookup u (tsVisited st0) of
            Just defName -> Right (FRef defName, st0)
            Nothing ->
                let mRhs =
                        case lookupVarEnv (tcTopBinds ctx) v of
                            Just e -> Just e
                            Nothing -> maybeUnfoldingTemplate (realIdUnfolding v)
                 in case mRhs of
                        Nothing ->
                            Left
                                ( "unsupported external binding without inspectable unfolding in offloaded GoI function: "
                                    ++ occNameString (getOccName v)
                                )
                        Just rhs ->
                            let defName = "def_" ++ idVarName v
                                st1 = st0{tsVisited = Map.insert u defName (tsVisited st0)}
                                topCtx = ctx{tcLocalVars = Map.empty}
                             in case transExpr topCtx rhs st1 of
                                    Left err -> Left err
                                    Right (rhsF, st2) ->
                                        let st3 = st2{tsDefs = tsDefs st2 ++ [(defName, rhsF)]}
                                         in Right (FRef defName, st3)

-- | Collect free local value variables referenced in a CoreExpr (from @tcLocalVars@).
collectUsedLocalIds :: TransCtx -> [Id] -> CoreExpr -> [Id]
collectUsedLocalIds ctx boundInit expr =
    let boundSet0 = Set.fromList (map uKey boundInit)
        go bset (Var v)
            | Set.member (uKey v) bset = []
            | Map.member (uKey v) (tcLocalVars ctx) = [v]
            | otherwise = []
        go _ (Lit _) = []
        go _ (Type _) = []
        go _ (Coercion _) = []
        go bset (Tick _ e) = go bset e
        go bset (Cast e _) = go bset e
        go bset (App f a) = go bset f ++ go bset a
        go bset (Lam b e) = go (Set.insert (uKey b) bset) e
        go bset (Let (NonRec b r) body) =
            go bset r ++ go (Set.insert (uKey b) bset) body
        go bset (Let (Rec bs) body) =
            let bset' = foldl' (\s (b, _) -> Set.insert (uKey b) s) bset bs
             in concatMap (go bset' . snd) bs ++ go bset' body
        go bset (Case sc b _ alts) =
            let bset' = Set.insert (uKey b) bset
             in go bset sc
                    ++ concatMap
                        ( \(Alt _ pvars rhs) ->
                            let bset'' = foldl' (\s pv -> Set.insert (uKey pv) s) bset' pvars
                             in go bset'' rhs
                        )
                        alts
        go bset (Pack _ _ e) = go bset e
        go bset (Unpack b1 b2 sc body) =
            go bset sc ++ go (Set.insert (uKey b1) (Set.insert (uKey b2) bset)) body
        dedupIds _ [] = []
        dedupIds seen (x : xs)
            | Set.member (uKey x) seen = dedupIds seen xs
            | otherwise = x : dedupIds (Set.insert (uKey x) seen) xs
     in dedupIds Set.empty (go boundSet0 expr)

transExpr :: TransCtx -> CoreExpr -> TransM FExpr
transExpr ctx expr0 =
    let expr = stripTicks expr0
     in case expr of
            Type _ -> failT "unexpected bare Type in value position"
            Coercion _ -> failT "unexpected bare Coercion in value position"
            Tick _ e -> transExpr ctx e
            Cast e co ->
                if coContainsUnivCo co
                    then failT "unsafe UnivCo cast rejected in offloaded GoI function"
                    else transExpr ctx e
            Lit (LitNumber _ n) ->
                bindT (requirePrimops ctx "numeric literal") $ \_ ->
                    pureT (FNum (fromIntegral n))
            Lit lit ->
                failT ("unsupported literal in offloaded GoI function: " ++ showSDocUnsafe (ppr lit))
            Var v -> transVar ctx v
            Lam b body
                | isTyVar b || isCoVar b || isDictId b || isDictTy (idType b) ->
                    transExpr ctx body
                | otherwise ->
                    case checkTypeSupported (tcOpts ctx) (idType b) of
                        Left err -> failT err
                        Right () ->
                            let nm = idVarName b
                                ctx' = ctx{tcLocalVars = Map.insert (uKey b) (FVar nm) (tcLocalVars ctx)}
                             in fmapT (FLam nm) (transExpr ctx' body)
            App _ _ ->
                case matchLitWord32 expr of
                    Just w ->
                        bindT (requirePrimops ctx "numeric literal") $ \_ ->
                            pureT (FNum w)
                    Nothing ->
                        let (hd0, allArgs) = collectArgs expr
                            hd = stripTicks hd0
                            valArgs = stripNonValArgs allArgs
                         in case hd of
                                Var v ->
                                    case checkIdTotalityAndPurity v of
                                        Left err -> failT err
                                        Right () ->
                                            case tryKnownHead ctx v allArgs of
                                                Just m -> m
                                                Nothing ->
                                                    bindT (transVar ctx v) $ \hdF ->
                                                        bindT (mapMT (transExpr ctx) valArgs) $ \argsF ->
                                                            pureT (foldl' FApp hdF argsF)
                                _ ->
                                    bindT (transExpr ctx hd) $ \hdF ->
                                        bindT (mapMT (transExpr ctx) valArgs) $ \argsF ->
                                            pureT (foldl' FApp hdF argsF)
            Let (NonRec b rhs) body
                | isTyVar b || isCoVar b || isDictId b || isDictTy (idType b) ->
                    transExpr ctx body
                | otherwise ->
                    case checkTypeSupported (tcOpts ctx) (idType b) of
                        Left err -> failT err
                        Right () ->
                            bindT (transExpr ctx rhs) $ \rhsF ->
                                let nm = idVarName b
                                    ctx' = ctx{tcLocalVars = Map.insert (uKey b) (FVar nm) (tcLocalVars ctx)}
                                 in bindT (transExpr ctx' body) $ \bodyF ->
                                        pureT (FLet nm rhsF bodyF)
            Let (Rec binds) body ->
                -- Lift local recursive group into closed top-level FDefs, abstracting any captured local vars!
                let recBinders = map fst binds
                    fvIds =
                        let rawFvs = concatMap (collectUsedLocalIds ctx recBinders . snd) binds
                            dedup _ [] = []
                            dedup s (x : xs)
                                | Set.member (uKey x) s = dedup s xs
                                | otherwise = x : dedup (Set.insert (uKey x) s) xs
                         in dedup Set.empty rawFvs
                    fvNames = map idVarName fvIds
                    fvArgs = [Map.findWithDefault (FVar (idVarName x)) (uKey x) (tcLocalVars ctx) | x <- fvIds]
                    fvBindMap = Map.fromList [(uKey x, FVar (idVarName x)) | x <- fvIds]
                 in bindT (mapMT (\b -> freshIdent ("lrec_" ++ idVarName b)) recBinders) $ \defNames ->
                        let recApps =
                                [ (uKey b, foldl' FApp (FRef dnm) fvArgs)
                                | (b, dnm) <- zip recBinders defNames
                                ]
                            recInnerApps =
                                [ (uKey b, foldl' FApp (FRef dnm) (map FVar fvNames))
                                | (b, dnm) <- zip recBinders defNames
                                ]
                            rhsCtx = ctx{tcLocalVars = Map.union (Map.fromList recInnerApps) fvBindMap}
                            bodyCtx = ctx{tcLocalVars = Map.union (Map.fromList recApps) (tcLocalVars ctx)}
                         in bindT
                                ( mapMT
                                    ( \((b, rhs), dnm) ->
                                        case checkTypeSupported (tcOpts ctx) (idType b) of
                                            Left err -> failT err
                                            Right () ->
                                                bindT (transExpr rhsCtx rhs) $ \rhsF ->
                                                    addDefT dnm (foldr FLam rhsF fvNames)
                                    )
                                    (zip binds defNames)
                                )
                                $ \_ -> transExpr bodyCtx body
            Case scrut bndr _ alts ->
                transCase ctx scrut bndr alts
            Pack _ _ _ -> failT "unsupported dependent Pack expression in offloaded GoI function"
            Unpack _ _ _ _ -> failT "unsupported dependent Unpack expression in offloaded GoI function"

--------------------------------------------------------------------------------
-- Case Expression Translation & Exhaustiveness Validation
--------------------------------------------------------------------------------

transCase :: TransCtx -> CoreExpr -> Id -> [CoreAlt] -> TransM FExpr
transCase ctx scrut bndr alts =
    bindT (transExpr ctx scrut) $ \scrutF -> do
        let bName = idVarName bndr
            bindScrut inner =
                -- Bind case binder only if actually referenced in alts
                let used = any (\(Alt _ _ rhs) -> not (null (collectUsedLocalIds (ctx{tcLocalVars = Map.singleton (uKey bndr) (FVar bName)}) [] rhs))) alts
                 in if used then FLet bName scrutF inner else inner
            ctxWithB = ctx{tcLocalVars = Map.insert (uKey bndr) (FVar bName) (tcLocalVars ctx)}
        case alts of
            [] -> failT "empty Case expression (bottom) rejected in offloaded GoI function"
            -- Single transparent unboxed wrapper case: case x of W32# u -> body / I# u -> body
            [Alt (DataAlt dc) [u] rhs]
                | occNameString (getOccName dc) `elem` ["W32#", "I#", "W#", "IS"] ->
                    bindT (requirePrimops ctx (occNameString (getOccName dc))) $ \_ ->
                        let uNm = idVarName u
                            ctx' = ctxWithB{tcLocalVars = Map.insert (uKey u) (FVar uNm) (tcLocalVars ctxWithB)}
                         in fmapT (\bodyF -> bindScrut (FLet uNm scrutF bodyF)) (transExpr ctx' rhs)
            -- Single 2-tuple destructuring: case p of (a, b) -> body
            [Alt (DataAlt dc) [a, b] rhs]
                | occNameString (getOccName dc) == "(,)" ->
                    let aNm = idVarName a
                        bNm = idVarName b
                        ctx' =
                            ctxWithB
                                { tcLocalVars =
                                    Map.insert (uKey a) (FVar aNm) $
                                        Map.insert (uKey b) (FVar bNm) (tcLocalVars ctxWithB)
                                }
                     in fmapT (\bodyF -> bindScrut (FLetPair aNm bNm scrutF bodyF)) (transExpr ctx' rhs)
            -- Single DEFAULT case (strict force / seq / wild evaluation): case e of _ -> body
            [Alt DEFAULT [] rhs] ->
                fmapT (\bodyF -> FLet bName scrutF bodyF) (transExpr ctxWithB rhs)
            _ ->
                case classifyAlts alts of
                    Left err -> failT err
                    Right (AltBool mF mT mDef) -> do
                        let rhsF = maybe mDef Just mF
                            rhsT = maybe mDef Just mT
                        case (rhsF, rhsT) of
                            (Just eF, Just eT) ->
                                bindT (transExpr ctxWithB eF) $ \f' ->
                                    bindT (transExpr ctxWithB eT) $ \t' ->
                                        case peepholeBoolCond scrutF of
                                            Just cond -> pureT (bindScrut (FIf cond t' f'))
                                            Nothing -> pureT (bindScrut (FApp (FApp scrutF f') t'))
                            _ -> failT "non-exhaustive Bool pattern match rejected at compile time"
                    Right (AltNat mZ mS mDef) -> do
                        let zE = maybe mDef Just mZ
                        case (zE, mS, mDef) of
                            (Just eZ, Just (pId, eS), _) ->
                                let pNm = idVarName pId
                                    ctxS = ctxWithB{tcLocalVars = Map.insert (uKey pId) (FVar pNm) (tcLocalVars ctxWithB)}
                                 in bindT (transExpr ctxWithB eZ) $ \z' ->
                                        bindT (transExpr ctxS eS) $ \s' ->
                                            pureT (bindScrut (FApp (FApp scrutF z') (FLam pNm s')))
                            (Just eZ, Nothing, Just eDef) ->
                                bindT (freshIdent "natP") $ \pNm ->
                                    bindT (transExpr ctxWithB eZ) $ \z' ->
                                        bindT (transExpr ctxWithB eDef) $ \d' ->
                                            pureT (bindScrut (FApp (FApp scrutF z') (FLam pNm d')))
                            _ -> failT "non-exhaustive Nat pattern match rejected at compile time"
                    Right (AltList mNil mCons mDef) -> do
                        let nE = maybe mDef Just mNil
                        case (nE, mCons, mDef) of
                            (Just eN, Just (hId, tId, eC), _) ->
                                let hNm = idVarName hId
                                    tNm = idVarName tId
                                    ctxC =
                                        ctxWithB
                                            { tcLocalVars =
                                                Map.insert (uKey hId) (FVar hNm) $
                                                    Map.insert (uKey tId) (FVar tNm) (tcLocalVars ctxWithB)
                                            }
                                 in bindT (transExpr ctxWithB eN) $ \n' ->
                                        bindT (transExpr ctxC eC) $ \c' ->
                                            pureT (bindScrut (FApp (FApp scrutF n') (FLam hNm (FLam tNm c'))))
                            (Just eN, Nothing, Just eDef) ->
                                bindT (freshIdent "lh") $ \hNm ->
                                    bindT (freshIdent "lt") $ \tNm ->
                                        bindT (transExpr ctxWithB eN) $ \n' ->
                                            bindT (transExpr ctxWithB eDef) $ \d' ->
                                                pureT (bindScrut (FApp (FApp scrutF n') (FLam hNm (FLam tNm d'))))
                            _ -> failT "non-exhaustive List pattern match rejected at compile time"
                    Right (AltTree mLeaf mNode mDef) ->
                        case (mLeaf, mNode, mDef) of
                            (Just (xId, eL), Just (lId, rId, eN), _) ->
                                let xNm = idVarName xId
                                    lNm = idVarName lId
                                    rNm = idVarName rId
                                    ctxL = ctxWithB{tcLocalVars = Map.insert (uKey xId) (FVar xNm) (tcLocalVars ctxWithB)}
                                    ctxN =
                                        ctxWithB
                                            { tcLocalVars =
                                                Map.insert (uKey lId) (FVar lNm) $
                                                    Map.insert (uKey rId) (FVar rNm) (tcLocalVars ctxWithB)
                                            }
                                 in bindT (transExpr ctxL eL) $ \l' ->
                                        bindT (transExpr ctxN eN) $ \n' ->
                                            pureT (bindScrut (FApp (FApp scrutF (FLam xNm l')) (FLam lNm (FLam rNm n'))))
                            _ -> failT "non-exhaustive GoITree pattern match rejected at compile time"
                    Right (AltLit lits mDef) ->
                        bindT (requirePrimops ctx "numeric literal case") $ \_ ->
                            case mDef of
                                Nothing -> failT "non-exhaustive numeric literal case (missing DEFAULT) rejected at compile time"
                                Just eDef ->
                                    bindT (transExpr ctxWithB eDef) $ \defF ->
                                        bindT (mapMT (\(k, e) -> fmapT (\e' -> (k, e')) (transExpr ctxWithB e)) lits) $ \litsF ->
                                            let buildChain [] = defF
                                                buildChain ((0, e0) : []) = FIf (FVar bName) defF e0
                                                buildChain ((k, ek) : rest) =
                                                    FIf (FOp2 FEq (FVar bName) (FNum k)) ek (buildChain rest)
                                             in pureT (FLet bName scrutF (buildChain litsF))

data ClassifiedAlts
    = AltBool (Maybe CoreExpr) (Maybe CoreExpr) (Maybe CoreExpr)
    | AltNat (Maybe CoreExpr) (Maybe (Id, CoreExpr)) (Maybe CoreExpr)
    | AltList (Maybe CoreExpr) (Maybe (Id, Id, CoreExpr)) (Maybe CoreExpr)
    | AltTree (Maybe (Id, CoreExpr)) (Maybe (Id, Id, CoreExpr)) (Maybe CoreExpr)
    | AltLit [(Word32, CoreExpr)] (Maybe CoreExpr)

classifyAlts :: [CoreAlt] -> Either String ClassifiedAlts
classifyAlts alts =
    let defAlt = case [rhs | Alt DEFAULT [] rhs <- alts] of
            (r : _) -> Just r
            [] -> Nothing
        nonDef = [a | a@(Alt con _ _) <- alts, con /= DEFAULT]
     in case nonDef of
            [] -> Left "unexpected DEFAULT-only multi-branch case"
            (Alt (LitAlt _) _ _ : _) -> do
                lits <-
                    forM nonDef $ \case
                        Alt (LitAlt (LitNumber _ n)) [] rhs -> Right (fromIntegral n, rhs)
                        _ -> Left "unsupported literal alternative in Case"
                Right (AltLit lits defAlt)
            (Alt (DataAlt dc0) _ _ : _) ->
                case occNameString (getOccName dc0) of
                    nm | nm == "False" || nm == "True" -> do
                        let fE = [r | Alt (DataAlt dc) [] r <- nonDef, occNameString (getOccName dc) == "False"]
                            tE = [r | Alt (DataAlt dc) [] r <- nonDef, occNameString (getOccName dc) == "True"]
                        Right (AltBool (listHead fE) (listHead tE) defAlt)
                    nm | nm == "Zero" || nm == "Succ" -> do
                        let zE = [r | Alt (DataAlt dc) [] r <- nonDef, occNameString (getOccName dc) == "Zero"]
                            sE = [(p, r) | Alt (DataAlt dc) [p] r <- nonDef, occNameString (getOccName dc) == "Succ"]
                        Right (AltNat (listHead zE) (listHead sE) defAlt)
                    nm | nm == "[]" || nm == ":" -> do
                        let nE = [r | Alt (DataAlt dc) [] r <- nonDef, occNameString (getOccName dc) == "[]"]
                            cE = [(h, t, r) | Alt (DataAlt dc) [h, t] r <- nonDef, occNameString (getOccName dc) == ":"]
                        Right (AltList (listHead nE) (listHead cE) defAlt)
                    nm | nm == "GLeaf" || nm == "GNode" -> do
                        let lE = [(x, r) | Alt (DataAlt dc) [x] r <- nonDef, occNameString (getOccName dc) == "GLeaf"]
                            nE = [(l, ri, r) | Alt (DataAlt dc) [l, ri] r <- nonDef, occNameString (getOccName dc) == "GNode"]
                        Right (AltTree (listHead lE) (listHead nE) defAlt)
                    other ->
                        Left ("unsupported algebraic data constructor in Case: " ++ other)
            _ -> Left "unsupported Case alternative shape in offloaded GoI function"
  where
    listHead [] = Nothing
    listHead (x : _) = Just x

--------------------------------------------------------------------------------
-- Top-Level Entry Point
--------------------------------------------------------------------------------

{- | Validate and translate a logical GHC Core function expression @f :: a %L -> b@
into a self-contained 'FProg' (with optional compile-time superoptimization).
-}
translateCoreFunctionToFProg ::
    GoIPluginOpts ->
    IdEnv CoreExpr ->
    CoreExpr ->
    Either String FProg
translateCoreFunctionToFProg opts topBinds fnExpr = do
    checkTypeSupported opts (exprType fnExpr)
    let ctx = TransCtx opts topBinds Map.empty
        st0 = TransState 0 [] Map.empty
    (mainF, stEnd) <- transExpr ctx fnExpr st0
    let rawProg = FProg (tsDefs stEnd) mainF
        finalProg = if gpoSuperopt opts then superoptFProg rawProg else rawProg
    -- Final safety audit: in Pure mode ensure zero hardware primitives survived
    when (gpoMode opts == Pure) $ do
        let hasHw (FNum _) = True
            hasHw (FOp2 _ _ _) = True
            hasHw (FSwitch _ _ _ _) = True
            hasHw (FIf _ _ _) = True
            hasHw (FLam _ b) = hasHw b
            hasHw (FApp f a) = hasHw f || hasHw a
            hasHw (FLet _ r b) = hasHw r || hasHw b
            hasHw (FPair a b) = hasHw a || hasHw b
            hasHw (FLetPair _ _ r b) = hasHw r || hasHw b
            hasHw _ = False
            FProg ds m = finalProg
        unless (not (hasHw m) && all (not . hasHw . snd) ds) $
            Left "pure mode (-fplugin-opt=Dependent.Plugin.GoI:pure) rejected hardware numeric cells in translated FProg"
    Right finalProg
