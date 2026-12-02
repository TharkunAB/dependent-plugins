{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE PatternSynonyms #-}

{- | Dependent Haskell equality saturation typechecker plugin.

This plugin solves both:

1. Explicit constructive proof witnesses @[W] EqSatProof a b@ (via
   'Dependent.EqSat.eqSat' and 'Dependent.EqSat.castEqSat'), compiling the
   extracted 'ProofTree' directly into a **100% @UnivCo@-free Core expression**
   invoking the underlying @EqSatLaw@ @foreach@ proof terms, @Refl@ pattern
   matches, and pure System FC coercions (verified by @-dcore-lint@!).
2. Unsolved bare nominal type equalities @[W] lhs ~# rhs@:
   * First-order goals run Stage 1 ("Data.CFTA.EGraph") + Stage 2
     ("Data.CFTA.EGraph.Proof"). Given+Axiom-only proofs emit pure System FC
     'CoercionN's (zero @UnivCo@); @EqSatLaw@ proofs emit 'PluginProv' with
     complete @UnivCoDeps@ unless @strict-fc@ is enabled.
   * Higher-order binder goals ('ForAllTy', 'DepFunTy', 'FunTy') run
     PLDI 2025 slotted equality saturation ("Data.CFTA.SlottedEGraph" via
     "Dependent.EqSat.HigherOrder").

= Plugin options (@-fplugin-opt=Dependent.Plugin.EqSat:...@)

* @strict-fc@ — never emit @UnivCo@ (still discharges pure System FC bare
  equalities AND zero-@UnivCo@ @EqSatProof@ Core proof terms!).
* @trace@ — print the extracted equational proof trace and mode to stderr.
* @iters=N@ — iteration budget (default 10).
* @nodes=N@ — e-node budget (default 4000).
* @matches=N@ — backoff match threshold (default 500).
-}
module Dependent.Plugin.EqSat (
    plugin,
    EqSatOpts (..),
    defaultEqSatOpts,
    parseEqSatOpts,
) where

import Control.Monad (foldM, guard, when)
import Data.Char (isAlpha, isSpace)
import Data.Either (rights)
import Data.Hashable (Hashable)
import Data.IORef (IORef, newIORef, readIORef, writeIORef)
import Data.List (intercalate, isPrefixOf, nub, nubBy)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe, isNothing, mapMaybe)
import Data.Set qualified as Set
import Data.Word (Word64)
import GHC.Generics (Generic)
import System.IO (hPutStrLn, stderr)
import Text.Read (readMaybe)

import Data.CFTA.EGraph (
    EGraph,
    Limits (..),
    Pattern (..),
    Report (..),
    Rule,
    SortPattern (..),
    Stop (..),
    addTermWith,
    emptyEGraph,
    rule,
    saturateUntilEqual,
 )
import Data.CFTA.EGraph.Proof (
    Direction (..),
    NamedRule,
    ProofEGraph,
    ProofTree (..),
    addProofTermWith,
    emptyProofEGraph,
    explain,
    namedRule,
    prettyProof,
    proofRules,
    proofSize,
    saturateUntilEqualWithProof,
 )
import Data.CFTA.SlottedEGraph (SlottedLimits (..))
import Data.CFTA.Term (Term, pattern Node)
import Dependent.EqSat.HigherOrder (hasHigherOrderBinder, proveHigherOrderSlotted)

import GHC.Core.Class (Class, classTyCon)
import GHC.Core.Coercion.Axiom (
    BranchIndex,
    Branched,
    CoAxBranch,
    CoAxiom,
    CoAxiomRule (BranchedAxiom),
    closedTyFamCoAxiom_maybe,
    coAxBranchCoVars,
    coAxBranchLHS,
    coAxBranchRHS,
    coAxBranchTyVars,
    coAxiomBranches,
    coAxiomNthBranch,
    fromBranches,
 )
import GHC.Core.FamInstEnv (apartnessCheck)
import GHC.Core.Predicate (EqRel (NomEq), Pred (ClassPred, EqPred), classifyPredType, mkNomEqPred)
import GHC.Core.TyCo.FVs (tyCoVarsOfTypeList)
import GHC.Core.TyCo.Rep (TyLit (..), Type (..), UnivCoProvenance (..))
import GHC.Data.List.Infinite qualified as Inf
import GHC.Data.Pair (Pair (..))
import GHC.Data.StringBuffer (stringToStringBuffer)
import GHC.Driver.Config.Parser (initParserOpts)
import GHC.Hs (GhcPs, LHsExpr)
import GHC.Hs.DocString (mkGeneratedHsDocStringGhc)
import GHC.Iface.Env (lookupOrig)
import GHC.Parser (parseExpression)
import GHC.Parser.Lexer (ParseResult (..), initParserState, unP)
import GHC.Parser.PostProcess (ECP (unECP), runPV)
import GHC.Plugins hiding (TcPlugin, (<>))
import GHC.Tc.Plugin (findImportedModule, tcPluginIO)
import GHC.Tc.Types (
    TcGblEnv (tcg_mod),
    TcM,
    TcPlugin (..),
    TcPluginM,
    TcPluginSolveResult (..),
    TcRef,
    unsafeTcPluginTcM,
 )
import GHC.Tc.Types.BasicTypes (TcBinder (..))
import GHC.Tc.Types.Constraint (
    Ct,
    Hole (..),
    HoleSort (..),
    Implication (..),
    ctEvCoercion,
    ctEvidence,
    ctLoc,
    ctPred,
    insolubleCt,
 )
import GHC.Tc.Types.CtLoc (CtLoc, CtLocEnv (ctl_bndrs, ctl_rdr), ctLocEnv, ctLocOrigin)
import GHC.Tc.Types.ErrCtxt (isSigMaybe)
import GHC.Tc.Types.Evidence (EvBindsVar, EvTerm (EvExpr), evCoercion)
import GHC.Tc.Types.Origin (CtOrigin (ExprHoleOrigin), SkolemInfoAnon (SigSkol))
import GHC.Tc.Utils.Env (tcLookupClass, tcLookupDataCon, tcLookupIdMaybe, tcLookupTyCon)
import GHC.Tc.Utils.Monad (getGblEnv, getGlobalRdrEnv, newTcRef, newUnique, readTcRef, updTcRef, writeTcRef)
import GHC.Tc.Utils.TcType (isMetaTyVar, tcEqType)
import GHC.Types.Unique (getKey)
import GHC.Unit.Finder qualified as Finder

{- Note [Zero-UnivCo Core proof synthesis for EqSatProof]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Bare nominal coercions @[W] lhs ~# rhs@ live in System FC's erasable coercion
language, which cannot invoke a value-level @foreach@ inductive proof term.
However, an explicit dictionary @[W] EqSatProof a b@ produces a value-level
'CoreExpr' of type @a :~: b@.

'compileProofToCore' compiles a 'ProofTree' into a 100% @UnivCo@-free Core
expression:
  1. Each 'SrcVerifiedLaw' leaf in the 'ProofTree' is instantiated with its
     matched type arguments (@Type@) and reified term arguments (via
     'reifyTypeToCore', turning 'TermVarTy' into @Var@, promoted 'DataCon's
     into 'dataConWrapId', and @T:f@ families into their term-level 'Id's).
  2. Each instantiated law call @e_i :: lhs_i :~: rhs_i@ is unpacked by a Core
     'Case' on @Refl@, binding a genuine System FC coercion variable
     @coVar_i :: lhs_i ~# rhs_i@.
  3. With all @coVar_i@ in scope, the entire 'ProofTree' ('PRefl', 'PSym',
     'PTrans', 'PCong', 'SrcGiven', 'SrcAxiom', and 'SrcVerifiedLaw') compiles
     into a single pure System FC 'CoercionN' @coFinal :: goalLhs ~# goalRhs@.
  4. The innermost body is @Refl \@k \@goalLhs \@goalRhs coFinal@, wrapped into
     the @EqSatProof@ dictionary via its newtype coercion.
-}

-- | Configuration options for "Dependent.Plugin.EqSat".
data EqSatOpts = EqSatOpts
    { eqStrictFC :: !Bool
    , eqTrace :: !Bool
    , eqLimits :: !Limits
    , eqMaxTyCons :: !Int
    }
    deriving (Eq, Show)

-- | Default plugin configuration: 10 iterations, 4,000 nodes, 500-match backoff.
defaultEqSatOpts :: EqSatOpts
defaultEqSatOpts =
    EqSatOpts
        { eqStrictFC = False
        , eqTrace = False
        , eqLimits = Limits 10 4000 500
        , eqMaxTyCons = 48
        }

-- | Parse comma-separated @-fplugin-opt=Dependent.Plugin.EqSat:...@ options.
parseEqSatOpts :: [CommandLineOption] -> Either String EqSatOpts
parseEqSatOpts raw = foldM step defaultEqSatOpts (concatMap splitCommas raw)
  where
    splitCommas s = case break (== ',') s of
        (chunk, []) -> [trim chunk | not (all isSpace chunk)]
        (chunk, _ : rest) -> [trim chunk | not (all isSpace chunk)] ++ splitCommas rest
    trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace
    stripKey k s
        | k `isPrefixOf` s = Just (drop (length k) s)
        | otherwise = Nothing
    readPos k v = case readMaybe v of
        Just n | n > 0 -> Right n
        _ -> Left ("Dependent.Plugin.EqSat: invalid positive Int for '" ++ k ++ "': " ++ v)
    step st opt
        | opt == "strict-fc" = Right st{eqStrictFC = True}
        | opt == "trace" = Right st{eqTrace = True}
        | Just v <- stripKey "iters=" opt = do
            n <- readPos "iters" v
            Right st{eqLimits = (eqLimits st){limitIterations = n}}
        | Just v <- stripKey "nodes=" opt = do
            n <- readPos "nodes" v
            Right st{eqLimits = (eqLimits st){limitNodes = n}}
        | Just v <- stripKey "matches=" opt = do
            n <- readPos "matches" v
            Right st{eqLimits = (eqLimits st){limitMatches = n}}
        | Just v <- stripKey "max-tcs=" opt = do
            n <- readPos "max-tcs" v
            Right st{eqMaxTyCons = n}
        | otherwise = Left ("Dependent.Plugin.EqSat: unrecognized option '" ++ opt ++ "'")

-- | GHC plugin entry point (registers both 'tcPlugin' and 'holeFitPlugin').
plugin :: Plugin
plugin =
    defaultPlugin
        { tcPlugin = \rawOpts ->
            Just $
                TcPlugin
                    { tcPluginInit = initState rawOpts
                    , tcPluginSolve = solveEqSat
                    , tcPluginRewrite = \_ -> emptyUFM
                    , tcPluginPostTc = \_ -> pure ()
                    , tcPluginShutdown = \_ -> pure ()
                    }
        , holeFitPlugin = \rawOpts -> Just (mkEqSatHoleFitPlugin rawOpts)
        , pluginRecompile = flagRecompile
        }

data EqSatEnv = EqSatEnv
    { eeLawTyCon :: !TyCon
    , eeProofCls :: !Class
    , eeTyEqTc :: !TyCon
    , eeReflDc :: !DataCon
    }

data PluginState = PluginState
    { psOpts :: !EqSatOpts
    , psEnv :: !(IORef (Maybe (Maybe EqSatEnv)))
    }

initState :: [CommandLineOption] -> TcPluginM PluginState
initState rawOpts = do
    let opts = either (const defaultEqSatOpts) id (parseEqSatOpts rawOpts)
    ref <- tcPluginIO (newIORef Nothing)
    pure (PluginState opts ref)

getEqSatEnv :: PluginState -> TcPluginM (Maybe EqSatEnv)
getEqSatEnv st = do
    cached <- tcPluginIO (readIORef (psEnv st))
    case cached of
        Just res -> pure res
        Nothing -> do
            found <- findImportedModule (mkModuleName "Dependent.EqSat") NoPkgQual
            res <- case found of
                Finder.Found _ modl ->
                    unsafeTcPluginTcM $ do
                        let eqMod = mkModule (stringToUnit "ghc-internal") (mkModuleName "GHC.Internal.Data.Type.Equality")
                        lawTc <- lookupOrig modl (mkTcOcc "EqSatLaw") >>= tcLookupTyCon
                        proofCls <- lookupOrig modl (mkTcOcc "EqSatProof") >>= tcLookupClass
                        tyEqTc <- lookupOrig eqMod (mkTcOcc ":~:") >>= tcLookupTyCon
                        reflDc <- lookupOrig eqMod (mkDataOcc "Refl") >>= tcLookupDataCon
                        pure (Just (EqSatEnv lawTc proofCls tyEqTc reflDc))
                _ -> pure Nothing
            tcPluginIO (writeIORef (psEnv st) (Just res))
            pure res

-- ---------------------------------------------------------------------------
-- Sorted e-graph representation of GHC Types and Kinds
-- ---------------------------------------------------------------------------

type UKey = Word64

uKey :: (Uniquable a) => a -> UKey
uKey = getKey . getUnique

-- | Term symbol in the sorted e-graph.
data EqSym
    = SymTyCon !UKey !Int
    | SymVar !UKey
    | SymTermApp !UKey
    | SymApp
    | SymLit !String
    deriving (Eq, Ord, Show, Generic)

instance Hashable EqSym

-- | Sort symbol representing GHC 'Kind's.
data SortSym
    = SortTyCon !UKey !Int
    | SortVar !UKey
    | SortApp
    | SortOpaque !String
    deriving (Eq, Ord, Show, Generic)

instance Hashable SortSym

-- | Reverse symbol table mapping e-graph keys back to GHC 'TyCon's, @Var@s, and 'TyLit's.
data SymTable = SymTable
    { stTyCons :: !(Map.Map UKey TyCon)
    , stVars :: !(Map.Map UKey Var)
    , stLits :: !(Map.Map String TyLit)
    , stPretty :: !(Map.Map EqSym String)
    }

emptySymTable :: SymTable
emptySymTable = SymTable Map.empty Map.empty Map.empty Map.empty

-- | Ground term carrying the sort at every node for 'addTermWith' and 'addProofTermWith'.
data SortedTerm = SortedTerm !(Maybe (Term SortSym)) !EqSym ![SortedTerm]

viewSorted :: SortedTerm -> (Maybe (Term SortSym), EqSym, [SortedTerm])
viewSorted (SortedTerm s f cs) = (s, f, cs)

litTag :: TyLit -> String
litTag = \case
    NumTyLit n -> "n:" ++ show n
    StrTyLit fs -> "s:" ++ unpackFS fs
    CharTyLit c -> "c:" ++ [c]
    other -> "o:" ++ showSDocUnsafe (ppr other)

prettyTyCon :: TyCon -> String
prettyTyCon tc =
    let s = getOccString tc
     in if "T:" `isPrefixOf` s then drop 2 s else s

translateKind :: Type -> Term SortSym
translateKind ty0 = case coreFullView ty0 of
    CastTy inner _ -> translateKind inner
    TyVarTy tv -> Node (SortVar (uKey tv)) []
    TermVarTy v -> Node (SortVar (uKey v)) []
    TyConApp tc args -> Node (SortTyCon (uKey tc) (length args)) (map translateKind args)
    AppTy f a -> Node SortApp [translateKind f, translateKind a]
    other -> Node (SortOpaque (showSDocUnsafe (ppr other))) []

translateSortPat :: VarSet -> Type -> SortPattern SortSym
translateSortPat patVars ty0 = case coreFullView ty0 of
    CastTy inner _ -> translateSortPat patVars inner
    TyVarTy tv
        | tv `elemVarSet` patVars -> SVar (patVarName tv)
        | otherwise -> SNode (SortVar (uKey tv)) []
    TermVarTy v
        | v `elemVarSet` patVars -> SVar (patVarName v)
        | otherwise -> SNode (SortVar (uKey v)) []
    TyConApp tc args -> SNode (SortTyCon (uKey tc) (length args)) (map (translateSortPat patVars) args)
    AppTy f a -> SNode SortApp [translateSortPat patVars f, translateSortPat patVars a]
    other -> SNode (SortOpaque (showSDocUnsafe (ppr other))) []

patVarName :: Var -> String
patVarName v = getOccString v ++ "#" ++ show (uKey v `mod` 10000)

-- | Translate a ground GHC @Type@ into a @SortedTerm@, extending t'SymTable'.
translateGround :: SymTable -> Type -> Maybe (SortedTerm, SymTable)
translateGround tbl0 ty0 = case coreFullView ty0 of
    CastTy inner kco
        | isReflCo kco -> translateGround tbl0 inner
        | otherwise -> Nothing
    TyVarTy tv ->
        let k = uKey tv
            sym = SymVar k
            sort = Just (translateKind (tyVarKind tv))
            tbl1 =
                tbl0
                    { stVars = Map.insert k tv (stVars tbl0)
                    , stPretty = Map.insert sym (getOccString tv) (stPretty tbl0)
                    }
         in Just (SortedTerm sort sym [], tbl1)
    TermVarTy v ->
        let k = uKey v
            sym = SymVar k
            sort = Just (translateKind (varType v))
            tbl1 =
                tbl0
                    { stVars = Map.insert k v (stVars tbl0)
                    , stPretty = Map.insert sym (getOccString v) (stPretty tbl0)
                    }
         in Just (SortedTerm sort sym [], tbl1)
    LitTy lit ->
        let tag = litTag lit
            sym = SymLit tag
            sort = Just (translateKind (typeKind ty0))
            tbl1 =
                tbl0
                    { stLits = Map.insert tag lit (stLits tbl0)
                    , stPretty = Map.insert sym (showSDocUnsafe (ppr lit)) (stPretty tbl0)
                    }
         in Just (SortedTerm sort sym [], tbl1)
    TermAppTy f arg -> do
        (argT, tbl1) <- translateGround tbl0 arg
        let k = uKey f
            sym = SymTermApp k
            sort = Just (translateKind (typeKind ty0))
            tbl2 =
                tbl1
                    { stVars = Map.insert k f (stVars tbl1)
                    , stPretty = Map.insert sym (getOccString f) (stPretty tbl1)
                    }
        Just (SortedTerm sort sym [argT], tbl2)
    AppTy f a -> do
        (fT, tbl1) <- translateGround tbl0 f
        (aT, tbl2) <- translateGround tbl1 a
        let sort = Just (translateKind (typeKind ty0))
            tbl3 = tbl2{stPretty = Map.insert SymApp "@" (stPretty tbl2)}
        Just (SortedTerm sort SymApp [fT, aT], tbl3)
    TyConApp tc args -> do
        (argTs, tbl1) <- translateMany translateGround tbl0 args
        let k = uKey tc
            sym = SymTyCon k (length args)
            sort = Just (translateKind (typeKind ty0))
            tbl2 =
                tbl1
                    { stTyCons = Map.insert k tc (stTyCons tbl1)
                    , stPretty = Map.insert sym (prettyTyCon tc) (stPretty tbl1)
                    }
        Just (SortedTerm sort sym argTs, tbl2)
    _ -> Nothing

-- | Translate a GHC @Type@ with pattern variables into a sorted 'Pattern', extending t'SymTable'.
translatePattern :: VarSet -> SymTable -> Type -> Maybe (Pattern SortSym EqSym, SymTable)
translatePattern patVars tbl0 ty0 = case coreFullView ty0 of
    CastTy inner kco
        | isReflCo kco -> translatePattern patVars tbl0 inner
        | otherwise -> Nothing
    TyVarTy tv
        | tv `elemVarSet` patVars ->
            let sp = translateSortPat patVars (tyVarKind tv)
             in Just (PSorted sp (PVar (patVarName tv)), tbl0)
        | otherwise ->
            let k = uKey tv
                sym = SymVar k
                sp = translateSortPat patVars (tyVarKind tv)
                tbl1 =
                    tbl0
                        { stVars = Map.insert k tv (stVars tbl0)
                        , stPretty = Map.insert sym (getOccString tv) (stPretty tbl0)
                        }
             in Just (PSorted sp (PNode sym []), tbl1)
    TermVarTy v
        | v `elemVarSet` patVars ->
            let sp = translateSortPat patVars (varType v)
             in Just (PSorted sp (PVar (patVarName v)), tbl0)
        | otherwise ->
            let k = uKey v
                sym = SymVar k
                sp = translateSortPat patVars (varType v)
                tbl1 =
                    tbl0
                        { stVars = Map.insert k v (stVars tbl0)
                        , stPretty = Map.insert sym (getOccString v) (stPretty tbl0)
                        }
             in Just (PSorted sp (PNode sym []), tbl1)
    LitTy lit ->
        let tag = litTag lit
            sym = SymLit tag
            sp = translateSortPat patVars (typeKind ty0)
            tbl1 =
                tbl0
                    { stLits = Map.insert tag lit (stLits tbl0)
                    , stPretty = Map.insert sym (showSDocUnsafe (ppr lit)) (stPretty tbl0)
                    }
         in Just (PSorted sp (PNode sym []), tbl1)
    TermAppTy f arg -> do
        (argP, tbl1) <- translatePattern patVars tbl0 arg
        let k = uKey f
            sym = SymTermApp k
            sp = translateSortPat patVars (typeKind ty0)
            tbl2 =
                tbl1
                    { stVars = Map.insert k f (stVars tbl1)
                    , stPretty = Map.insert sym (getOccString f) (stPretty tbl1)
                    }
        Just (PSorted sp (PNode sym [argP]), tbl2)
    AppTy f a -> do
        (fP, tbl1) <- translatePattern patVars tbl0 f
        (aP, tbl2) <- translatePattern patVars tbl1 a
        let sp = translateSortPat patVars (typeKind ty0)
            tbl3 = tbl2{stPretty = Map.insert SymApp "@" (stPretty tbl2)}
        Just (PSorted sp (PNode SymApp [fP, aP]), tbl3)
    TyConApp tc args -> do
        (argPs, tbl1) <- translateMany (translatePattern patVars) tbl0 args
        let k = uKey tc
            sym = SymTyCon k (length args)
            sp = translateSortPat patVars (typeKind ty0)
            tbl2 =
                tbl1
                    { stTyCons = Map.insert k tc (stTyCons tbl1)
                    , stPretty = Map.insert sym (prettyTyCon tc) (stPretty tbl1)
                    }
        Just (PSorted sp (PNode sym argPs), tbl2)
    _ -> Nothing

translateMany :: (SymTable -> a -> Maybe (b, SymTable)) -> SymTable -> [a] -> Maybe ([b], SymTable)
translateMany _ tbl [] = Just ([], tbl)
translateMany f tbl (x : xs) = do
    (y, tbl1) <- f tbl x
    (ys, tbl2) <- translateMany f tbl1 xs
    Just (y : ys, tbl2)

reconstructType :: SymTable -> Term EqSym -> Maybe Type
reconstructType tbl = go
  where
    go (Node sym args) = case (sym, args) of
        (SymTyCon k _, _) -> do
            tc <- Map.lookup k (stTyCons tbl)
            mkTyConApp tc <$> traverse go args
        (SymVar k, []) -> do
            v <- Map.lookup k (stVars tbl)
            pure (if isTyVar v then TyVarTy v else TermVarTy v)
        (SymTermApp k, [a]) -> do
            f <- Map.lookup k (stVars tbl)
            TermAppTy f <$> go a
        (SymApp, [f, a]) -> mkAppTy <$> go f <*> go a
        (SymLit tag, []) -> LitTy <$> Map.lookup tag (stLits tbl)
        _ -> Nothing

-- ---------------------------------------------------------------------------
-- Rule harvesting: Givens, Closed Type Family axioms, and EqSatLaw witnesses
-- ---------------------------------------------------------------------------

-- | One binder on a harvested equality law (type argument vs retained @foreach@ value argument).
data LawBinder
    = LBType !TyVar
    | LBTerm !DepFunTyFlag !Id

-- | Metadata for an in-scope equality law witness so Core or surface synthesis can invoke it directly.
data LawMeta = LawMeta
    { lmName :: !String
    , lmId :: !Id
    , lmPropTy :: !Type
    , lmOuterBinders :: ![LawBinder]
    , lmInnerBinders :: ![LawBinder]
    , lmIsWrapped :: !Bool
    }

-- | Provenance of a harvested rewrite rule.
data RuleSource
    = SrcGiven !String !CoercionN
    | SrcAxiom !String !(CoAxiom Branched) !BranchIndex ![TyVar]
    | SrcVerifiedLaw !LawMeta

ruleSourceLabel :: RuleSource -> String
ruleSourceLabel = \case
    SrcGiven s _ -> "given:" ++ s
    SrcAxiom s _ idx _ -> "axiom:" ++ s ++ "#" ++ show idx
    SrcVerifiedLaw lm -> "law:" ++ lmName lm

data HarvestedRule = HarvestedRule
    { hrSource :: !RuleSource
    , hrFastRules :: ![Rule SortSym EqSym]
    , hrProofRules :: ![NamedRule RuleSource SortSym EqSym]
    , hrRawEq :: !([Var], Type, Type)
    }

mkBidirectional ::
    RuleSource ->
    Bool ->
    ([Var], Type, Type) ->
    Pattern SortSym EqSym ->
    Pattern SortSym EqSym ->
    HarvestedRule
mkBidirectional src allowBackward rawEq lhsPat rhsPat =
    let fwdFast = rights [rule lhsPat rhsPat]
        bwdFast = if allowBackward && not (isBareVar rhsPat) then rights [rule rhsPat lhsPat] else []
        fwdProof = rights [namedRule src Forward lhsPat rhsPat]
        bwdProof =
            if allowBackward && not (isBareVar rhsPat)
                then rights [namedRule src Backward rhsPat lhsPat]
                else []
     in HarvestedRule
            { hrSource = src
            , hrFastRules = fwdFast ++ bwdFast
            , hrProofRules = fwdProof ++ bwdProof
            , hrRawEq = rawEq
            }

isBareVar :: Pattern s f -> Bool
isBareVar (PVar _) = True
isBareVar (PSorted _ p) = isBareVar p
isBareVar _ = False

-- | Harvest ground Given nominal equalities from in-scope Given constraints.
harvestGivens :: SymTable -> [Ct] -> ([HarvestedRule], SymTable)
harvestGivens tbl0 = foldl' step ([], tbl0) . zip [0 :: Int ..]
  where
    step (acc, tbl) (idx, ct) =
        let eqs = extractGivenEq ct
         in foldl' (addOne idx) (acc, tbl) eqs
    addOne idx (acc, tbl) (lhs, rhs, co) =
        case translatePattern emptyVarSet tbl lhs of
            Nothing -> (acc, tbl)
            Just (pL, tbl1) -> case translatePattern emptyVarSet tbl1 rhs of
                Nothing -> (acc, tbl)
                Just (pR, tbl2) ->
                    let lbl = "g" ++ show idx
                        hr = mkBidirectional (SrcGiven lbl co) True ([], lhs, rhs) pL pR
                     in (hr : acc, tbl2)

extractGivenEq :: Ct -> [(Type, Type, CoercionN)]
extractGivenEq ct =
    let co = ctEvCoercion (ctEvidence ct)
     in case classifyPredType (ctPred ct) of
            EqPred NomEq lhs rhs
                | typeKind lhs `tcEqType` typeKind rhs
                , not (lhs `tcEqType` rhs) ->
                    [(lhs, rhs, co)]
            ClassPred cls args
                | getOccString cls `elem` ["~", "~~"]
                , rhs : lhs : _ <- reverse args
                , typeKind lhs `tcEqType` typeKind rhs
                , not (lhs `tcEqType` rhs) ->
                    let selCo = mkSelCo (SelTyCon (length args - 1) Nominal) co
                        Pair l r = coercionKind selCo
                     in [(lhs, rhs, selCo) | l `tcEqType` lhs && r `tcEqType` rhs]
            _ -> []

-- | Harvest reachable closed type-family (@SourceTable@) axioms from seed types.
harvestAxioms :: Int -> SymTable -> [Type] -> ([HarvestedRule], SymTable)
harvestAxioms maxTcs tbl0 seedTys =
    let initTcs = nubBy (==) (concatMap (nonDetEltsUniqSet . tyConsOfType) seedTys)
        allTcs = take maxTcs (reachableTyCons Set.empty initTcs)
     in foldl' addTyCon ([], tbl0) allTcs
  where
    reachableTyCons _ [] = []
    reachableTyCons seen (tc : rest)
        | uKey tc `Set.member` seen = reachableTyCons seen rest
        | otherwise =
            let seen' = Set.insert (uKey tc) seen
                more =
                    concatMap
                        (nonDetEltsUniqSet . tyConsOfType)
                        ( map (varType . binderVar) (tyConBinders tc)
                            ++ [tyConResKind tc]
                            ++ concat [coAxBranchLHS br ++ [coAxBranchRHS br] | (_, _, br) <- tyConBranches tc]
                        )
                        ++ [dataConTyCon dc | Just dc <- [isPromotedDataCon_maybe tc]]
             in tc : reachableTyCons seen' (more ++ rest)

    tyConBranches :: TyCon -> [(CoAxiom Branched, BranchIndex, CoAxBranch)]
    tyConBranches tc = case famTyConFlav_maybe tc of
        Just (ClosedTypeFamilyTyCon ctf)
            | Just ax <- closedTyFamCoAxiom_maybe ctf ->
                [(ax, idx, br) | (idx, br) <- zip [0 :: Int ..] (fromBranches (coAxiomBranches ax))]
        _ -> []

    addTyCon (acc, tbl) tc =
        foldl' (addBranch tc) (acc, tbl) (tyConBranches tc)

    addBranch tc (acc, tbl) (ax, idx, br)
        | not (null (coAxBranchCoVars br)) = (acc, tbl)
        | otherwise =
            let tvs = coAxBranchTyVars br
                patSet = mkVarSet tvs
                lhsTy = mkTyConApp tc (coAxBranchLHS br)
                rhsTy = coAxBranchRHS br
             in if not (typeKind lhsTy `tcEqType` typeKind rhsTy)
                    then (acc, tbl)
                    else case translatePattern patSet tbl lhsTy of
                        Nothing -> (acc, tbl)
                        Just (pL, tbl1) -> case translatePattern patSet tbl1 rhsTy of
                            Nothing -> (acc, tbl)
                            Just (pR, tbl2) ->
                                let src = SrcAxiom (prettyTyCon tc) ax idx tvs
                                    hr = mkBidirectional src True (tvs, lhsTy, rhsTy) pL pR
                                 in (hr : acc, tbl2)

-- | Harvest user-declared @EqSatLaw@ witnesses currently in scope in the module.
harvestScopedLaws :: TyCon -> SymTable -> TcPluginM ([HarvestedRule], [Type], SymTable)
harvestScopedLaws lawTc tbl0 = do
    ids <- unsafeTcPluginTcM $ do
        rdrEnv <- getGlobalRdrEnv
        let names = [greName gre | gre <- globalRdrEnvElts rdrEnv, isValName (greName gre)]
        catMaybesM (map tcLookupIdMaybe names)
    pure (foldl' addLawId ([], [], tbl0) ids)
  where
    catMaybesM [] = pure []
    catMaybesM (act : rest) = do
        mb <- act
        xs <- catMaybesM rest
        pure (maybe xs (: xs) mb)

    addLawId acc@(hrs, seeds, tbl) ident =
        case peelEqSatLaw lawTc (idType ident) of
            Nothing -> acc
            Just (outerBndrs, propTy, innerBndrs, lhs, rhs)
                | not (typeKind lhs `tcEqType` typeKind rhs) -> acc
                | otherwise ->
                    let pvs = map lawBinderVar (outerBndrs ++ innerBndrs)
                        patSet = mkVarSet pvs
                        meta =
                            LawMeta
                                { lmName = getOccString ident
                                , lmId = ident
                                , lmPropTy = propTy
                                , lmOuterBinders = outerBndrs
                                , lmInnerBinders = innerBndrs
                                , lmIsWrapped = True
                                }
                     in case translatePattern patSet tbl lhs of
                            Nothing -> acc
                            Just (pL, tbl1) -> case translatePattern patSet tbl1 rhs of
                                Nothing -> acc
                                Just (pR, tbl2) ->
                                    let hr = mkBidirectional (SrcVerifiedLaw meta) True (pvs, lhs, rhs) pL pR
                                     in (hr : hrs, lhs : rhs : seeds, tbl2)

lawBinderVar :: LawBinder -> Var
lawBinderVar (LBType tv) = tv
lawBinderVar (LBTerm _ v) = v

peelEqSatLaw :: TyCon -> Type -> Maybe ([LawBinder], Type, [LawBinder], Type, Type)
peelEqSatLaw lawTc = goOuter []
  where
    goOuter acc ty0 = case coreFullView ty0 of
        ForAllTy _ b body -> goOuter (LBType (binderVar b) : acc) body
        DepFunTy vis b body -> goOuter (LBTerm vis b : acc) body
        TyConApp tc [propTy]
            | tc == lawTc -> do
                (innerBndrs, lhs, rhs) <- peelLawProp [] propTy
                pure (reverse acc, propTy, innerBndrs, lhs, rhs)
        _ -> Nothing

peelLawProp :: [LawBinder] -> Type -> Maybe ([LawBinder], Type, Type)
peelLawProp acc ty0 = case coreFullView ty0 of
    ForAllTy _ b body -> peelLawProp (LBType (binderVar b) : acc) body
    DepFunTy vis b body -> peelLawProp (LBTerm vis b : acc) body
    TyConApp tc args
        | getOccString tc `elem` [":~:", ":~~:"]
        , rhs : lhs : _ <- reverse args ->
            Just (reverse acc, lhs, rhs)
    _ -> Nothing

-- ---------------------------------------------------------------------------
-- Compiling ProofTree into:
--   (1) Pure System FC CoercionN (no UnivCo) for Given+Axiom proofs
--   (2) 100% UnivCo-free CoreExpr proof term for EqSatProof (even with EqSatLaw!)
--   (3) PluginProv fallback for bare nominal equalities using EqSatLaw
-- ---------------------------------------------------------------------------

-- | Result of compiling a 'ProofTree' to a GHC 'CoercionN'.
data CompiledCoercion
    = PureSystemFC !CoercionN
    | WithPluginProv !CoercionN ![String]

compileProofCoercion ::
    SymTable ->
    Type ->
    Type ->
    ProofTree RuleSource SortSym EqSym ->
    Maybe CompiledCoercion
compileProofCoercion tbl goalLhs goalRhs pt =
    case evalCoercionWith tbl Map.empty pt of
        Just co
            | let Pair l r = coercionKind co
            , l `tcEqType` goalLhs && r `tcEqType` goalRhs ->
                Just (PureSystemFC co)
        _ ->
            let usedGivenCos = [gCo | (SrcGiven _ gCo, _) <- proofRules pt]
                usedLawNames = nub [ruleSourceLabel src | (src, _) <- proofRules pt]
                provStr = "dependent-eqsat:" ++ intercalate "," (take 4 usedLawNames)
                prov = PluginProv provStr
                univCo = mkUnivCo prov usedGivenCos Nominal goalLhs goalRhs
             in Just (WithPluginProv univCo usedLawNames)

{- | Compile a 'ProofTree' into a pure System FC 'CoercionN', using @lawCoMap@
for any 'SrcVerifiedLaw' steps that have been unpacked via Core @case Refl@.
-}
evalCoercionWith ::
    SymTable ->
    Map.Map Int CoercionN ->
    ProofTree RuleSource SortSym EqSym ->
    Maybe CoercionN
evalCoercionWith tbl lawCoMap pt0 = fst <$> go 0 pt0
  where
    go !idx = \case
        PRefl t -> (\ty -> (mkNomReflCo ty, idx)) <$> reconstructType tbl t
        PSym p -> do
            (c, idx1) <- go idx p
            pure (mkSymCo c, idx1)
        PTrans p q -> do
            (c1, idx1) <- go idx p
            (c2, idx2) <- go idx1 q
            let Pair _ r1 = coercionKind c1
                Pair l2 _ = coercionKind c2
            guard (r1 `tcEqType` l2)
            pure (mkTransCo c1 c2, idx2)
        PCong sym childProofs -> do
            (childCos, idx1) <- goMany idx childProofs
            co <- case (sym, childCos) of
                (SymTyCon k _, _) -> do
                    tc <- Map.lookup k (stTyCons tbl)
                    let roles = take (length childCos) (Inf.toList (tyConRolesX Nominal tc))
                    guard (all (== Nominal) roles)
                    pure (mkTyConAppCo Nominal tc childCos)
                (SymTermApp k, [cArg]) -> do
                    f <- Map.lookup k (stVars tbl)
                    guard (maybe False (const True) (splitFunTy_maybe (varType f)))
                    pure (mkTermAppCo f cArg)
                (SymApp, [cF, cA]) -> pure (mkAppCo cF cA)
                (SymVar k, []) -> do
                    v <- Map.lookup k (stVars tbl)
                    pure (mkNomReflCo (if isTyVar v then TyVarTy v else TermVarTy v))
                (SymLit tag, []) -> do
                    lit <- Map.lookup tag (stLits tbl)
                    pure (mkNomReflCo (LitTy lit))
                _ -> Nothing
            pure (co, idx1)
        PRule src dir _ _ varSubst _ -> case src of
            SrcGiven _ co -> Just (if dir == Forward then co else mkSymCo co, idx)
            SrcAxiom _ ax idxBr tvs -> do
                instTys <-
                    traverse
                        ( \tv -> do
                            term <- Map.lookup (patVarName tv) varSubst
                            reconstructType tbl term
                        )
                        tvs
                let br = coAxiomNthBranch ax idxBr
                    subst = zipTvSubst tvs instTys
                    lhsInst = substTys subst (coAxBranchLHS br)
                guard (apartnessCheck lhsInst br)
                let baseCo = mkAxInstCo Nominal (BranchedAxiom ax idxBr) instTys []
                pure (if dir == Forward then baseCo else mkSymCo baseCo, idx)
            SrcVerifiedLaw _ -> do
                baseCo <- Map.lookup idx lawCoMap
                pure (if dir == Forward then baseCo else mkSymCo baseCo, idx + 1)

    goMany !idx [] = Just ([], idx)
    goMany !idx (p : ps) = do
        (c, idx1) <- go idx p
        (cs, idx2) <- goMany idx1 ps
        pure (c : cs, idx2)

-- | Collect all 'SrcVerifiedLaw' leaf applications in the exact traversal order of 'evalCoercionWith'.
collectLawLeaves :: ProofTree RuleSource SortSym EqSym -> [(Int, LawMeta, Map.Map String (Term EqSym))]
collectLawLeaves pt0 = snd (go 0 pt0)
  where
    go !idx = \case
        PRefl _ -> (idx, [])
        PSym p -> go idx p
        PTrans p q ->
            let (idx1, xs) = go idx p
                (idx2, ys) = go idx1 q
             in (idx2, xs ++ ys)
        PCong _ ps ->
            foldl'
                (\(i, acc) p -> let (i', xs) = go i p in (i', acc ++ xs))
                (idx, [])
                ps
        PRule (SrcVerifiedLaw lm) _ _ _ varSubst _ -> (idx + 1, [(idx, lm, varSubst)])
        PRule{} -> (idx, [])

{- | Synthesize a **100% 'UnivCo'-free Core expression** of type @goalLhs :~: goalRhs@
from a 'ProofTree', invoking every 'EqSatLaw' proof term in Core and unpacking
its 'Refl' into a genuine System FC coercion variable.
See Note [Zero-UnivCo Core proof synthesis for EqSatProof].
-}
compileProofToCore ::
    EqSatEnv ->
    SymTable ->
    Kind ->
    Type ->
    Type ->
    ProofTree RuleSource SortSym EqSym ->
    TcM (Maybe CoreExpr)
compileProofToCore env tbl goalKind goalLhs goalRhs pt = do
    let lawLeaves = collectLawLeaves pt
    mbUnpacks <- buildUnpacks lawLeaves
    case mbUnpacks of
        Nothing -> pure Nothing
        Just unpacks -> do
            -- Refl's worker has type @forall {k} {a :: k} {b :: k}. (b ~# a) => a :~: b@,
            -- so each unpacked coVar has kind @rhsInst ~# lhsInst@ (flip via mkSymCo)
            -- and the final Refl takes @mkSymCo coFinal :: goalRhs ~# goalLhs@.
            let lawCoMap = Map.fromList [(idx, mkSymCo (mkCoVarCo coVar)) | (idx, _, _, coVar) <- unpacks]
            case evalCoercionWith tbl lawCoMap pt of
                Nothing -> pure Nothing
                Just coFinal
                    | let Pair cL cR = coercionKind coFinal
                    , cL `tcEqType` goalLhs && cR `tcEqType` goalRhs -> do
                        let resTy = mkTyConApp (eeTyEqTc env) [goalKind, goalLhs, goalRhs]
                            baseRefl =
                                mkCoreConApps
                                    (eeReflDc env)
                                    [Type goalKind, Type goalLhs, Type goalRhs, Coercion (mkSymCo coFinal)]
                            wrapped =
                                foldr
                                    ( \(_, callExpr, wildId, coVar) body ->
                                        Case callExpr wildId resTy [Alt (DataAlt (eeReflDc env)) [coVar] body]
                                    )
                                    baseRefl
                                    unpacks
                        pure (Just wrapped)
                _ -> pure Nothing
  where
    buildUnpacks [] = pure (Just [])
    buildUnpacks ((idx, lm, varSubst) : rest) = do
        mbCall <- buildLawCall env tbl lm varSubst
        case mbCall of
            Nothing -> pure Nothing
            Just callExpr ->
                case splitTyConApp_maybe (coreFullView (exprType callExpr)) of
                    Just (tc, [_, lhsInst, rhsInst])
                        | tc == eeTyEqTc env -> do
                            uWild <- newUnique
                            uCo <- newUnique
                            let wildId = mkSysLocal (fsLit "eqsat_w") uWild ManyTy (exprType callExpr)
                                -- Refl's worker binds @(rhsInst ~# lhsInst)@.
                                coVar = mkCoVar (mkSystemName uCo (mkVarOcc "eqsat_co")) (mkNomEqPred rhsInst lhsInst)
                            mbRest <- buildUnpacks rest
                            pure (((idx, callExpr, wildId, coVar) :) <$> mbRest)
                    _ -> pure Nothing

-- | Build the Core expression calling @unEqSatLaw (lmId lm)@ with matched type & reified value arguments.
buildLawCall ::
    EqSatEnv ->
    SymTable ->
    LawMeta ->
    Map.Map String (Term EqSym) ->
    TcM (Maybe CoreExpr)
buildLawCall env tbl lm varSubst = do
    mbOuter <- applyBinders (Var (lmId lm)) [] (lmOuterBinders lm)
    case mbOuter of
        Nothing -> pure Nothing
        Just (eOuter, tvPairs) -> do
            let propTyInst = substTyWith (map fst tvPairs) (map snd tvPairs) (lmPropTy lm)
                unwrapCo = mkUnbranchedAxInstCo Representational (newTyConCo (eeLawTyCon env)) [propTyInst] []
                eUnwrapped = Cast eOuter unwrapCo
            mbInner <- applyBinders eUnwrapped tvPairs (lmInnerBinders lm)
            pure (fst <$> mbInner)
  where
    applyBinders e acc [] = pure (Just (e, acc))
    applyBinders e acc (b : bs) =
        case Map.lookup (patVarName (lawBinderVar b)) varSubst >>= reconstructType tbl of
            Nothing -> pure Nothing
            Just argTy -> case b of
                LBType tv -> applyBinders (App e (Type argTy)) ((tv, argTy) : acc) bs
                LBTerm _ _ -> do
                    mbVal <- reifyTypeToCore argTy
                    case mbVal of
                        Nothing -> pure Nothing
                        Just valExpr -> applyBinders (App e valExpr) acc bs

-- | Reify a promoted Dependent Haskell 'Type' back into its runtime Core expression.
reifyTypeToCore :: Type -> TcM (Maybe CoreExpr)
reifyTypeToCore ty0 = case coreFullView ty0 of
    CastTy inner _ -> reifyTypeToCore inner
    TermVarTy v -> pure (Just (Var v))
    TermAppTy f arg -> do
        ma <- reifyTypeToCore arg
        pure (App (Var f) <$> ma)
    AppTy f a -> do
        mf <- reifyTypeToCore f
        ma <- reifyTypeToCore a
        pure (App <$> mf <*> ma)
    TyConApp tc args
        | Just dc <- isPromotedDataCon_maybe tc
        , isVanillaDataCon dc -> do
            let nUniv = length (dataConUnivTyVars dc)
                (univTys, valTys) = splitAt nUniv args
            mbVals <- traverse reifyTypeToCore valTys
            pure ((\vs -> mkCoreApps (Var (dataConWrapId dc)) (map Type univTys ++ vs)) <$> sequence mbVals)
        | "T:" `isPrefixOf` getOccString tc -> do
            let varStr = drop 2 (getOccString tc)
            nm <- lookupOrig (nameModule (tyConName tc)) (mkVarOcc varStr)
            mbFun <- tcLookupIdMaybe nm
            case mbFun of
                Nothing -> pure Nothing
                Just funId -> applyToFunId (Var funId) (idType funId) args
    _ -> pure Nothing
  where
    applyToFunId e _ [] = pure (Just e)
    applyToFunId e funTy (a : as) = case coreFullView funTy of
        ForAllTy _ b body ->
            let body' = substTyWith [binderVar b] [a] body
             in applyToFunId (App e (Type a)) body' as
        DepFunTy _ _ body -> do
            mbVal <- reifyTypeToCore a
            case mbVal of
                Nothing -> pure Nothing
                Just valExpr -> applyToFunId (App e valExpr) body as
        FunTy{ft_res = res} -> do
            mbVal <- reifyTypeToCore a
            case mbVal of
                Nothing -> pure Nothing
                Just valExpr -> applyToFunId (App e valExpr) res as
        _ -> pure Nothing

-- | Wrap a Core expression @proof :: a :~: b@ into an @EqSatProof @k a b@ dictionary.
wrapEqSatProofDict :: Class -> Kind -> Type -> Type -> CoreExpr -> CoreExpr
wrapEqSatProofDict cls k lhs rhs proofExpr =
    let tc = classTyCon cls
     in if isNewTyCon tc
            then
                let co = mkSymCo (mkUnbranchedAxInstCo Representational (newTyConCo tc) [k, lhs, rhs] [])
                 in Cast proofExpr co
            else mkCoreConApps (tyConSingleDataCon tc) [Type k, Type lhs, Type rhs, proofExpr]

-- ---------------------------------------------------------------------------
-- TcPluginSolve entry point
-- ---------------------------------------------------------------------------

data CandidateGoal
    = BareNominalCand !Ct !Type !Type
    | ExplicitProofCand !Ct !Class !Kind !Type !Type

candEndpoints :: CandidateGoal -> (Type, Type)
candEndpoints (BareNominalCand _ l r) = (l, r)
candEndpoints (ExplicitProofCand _ _ _ l r) = (l, r)

classifyWanted :: Maybe EqSatEnv -> Ct -> Maybe CandidateGoal
classifyWanted mbEnv ct
    | insolubleCt ct = Nothing
    | hasCoercionHole predTy = Nothing
    | any isMetaTyVar (tyCoVarsOfTypeList predTy) = Nothing
    | otherwise = case classifyPredType predTy of
        ClassPred cls [k, lhs, rhs]
            | Just env <- mbEnv
            , cls == eeProofCls env
            , typeKind lhs `tcEqType` k
            , typeKind rhs `tcEqType` k ->
                Just (ExplicitProofCand ct cls k lhs rhs)
        EqPred NomEq lhs rhs
            | typeKind lhs `tcEqType` typeKind rhs
            , not (lhs `tcEqType` rhs) ->
                Just (BareNominalCand ct lhs rhs)
        _ -> Nothing
  where
    predTy = ctPred ct

isSpeculativeHoleCt :: Ct -> Bool
isSpeculativeHoleCt ct = case ctLocOrigin (ctLoc ct) of
    ExprHoleOrigin _ -> True
    _ -> False

solveEqSat :: PluginState -> EvBindsVar -> [Ct] -> [Ct] -> TcPluginM TcPluginSolveResult
solveEqSat st _evBindsVar givens wanteds
    | null wanteds = pure (TcPluginOk [] [])
    | otherwise = do
        mbEnv <- getEqSatEnv st
        let candidates = mapMaybe (classifyWanted mbEnv) wanteds
        if null candidates
            then pure (TcPluginOk [] [])
            else do
                let opts = psOpts st
                (lawRules, lawSeeds, tbl1) <- case mbEnv of
                    Nothing -> pure ([], [], emptySymTable)
                    Just env -> harvestScopedLaws (eeLawTyCon env) emptySymTable
                let (givenRules, tbl2) = harvestGivens tbl1 givens
                    goalTys = concat [[l, r] | c <- candidates, let (l, r) = candEndpoints c]
                    givenTys = concat [[l, r] | ct <- givens, (l, r, _) <- extractGivenEq ct]
                    (axiomRules, tbl3) =
                        harvestAxioms (eqMaxTyCons opts) tbl2 (goalTys ++ givenTys ++ lawSeeds)
                    allHarvested = givenRules ++ axiomRules ++ lawRules
                    fastRules = concatMap hrFastRules allHarvested
                    proofRulesList = concatMap hrProofRules allHarvested
                    rawEqs = map hrRawEq allHarvested
                solved <- solveAll opts mbEnv tbl3 fastRules proofRulesList rawEqs candidates
                pure (TcPluginOk solved [])

solveAll ::
    EqSatOpts ->
    Maybe EqSatEnv ->
    SymTable ->
    [Rule SortSym EqSym] ->
    [NamedRule RuleSource SortSym EqSym] ->
    [([Var], Type, Type)] ->
    [CandidateGoal] ->
    TcPluginM [(EvTerm, Ct)]
solveAll opts mbEnv tbl0 fastRules proofRulesList rawEqs = fmap concat . traverse solveOne
  where
    solveOne cand =
        let (lhs, rhs) = candEndpoints cand
         in if hasHigherOrderBinder lhs || hasHigherOrderBinder rhs
                then solveHigherOrder cand lhs rhs
                else solveFirstOrder cand lhs rhs

    -- Higher-order binder-bearing goals (ForAllTy, DepFunTy, FunTy) via Data.CFTA.SlottedEGraph.
    solveHigherOrder cand lhs rhs =
        case cand of
            BareNominalCand ct _ _
                | not (eqStrictFC opts) ->
                    let slLimits = SlottedLimits (limitIterations (eqLimits opts)) (limitNodes (eqLimits opts))
                     in if proveHigherOrderSlotted slLimits rawEqs lhs rhs
                            then do
                                when (eqTrace opts && not (isSpeculativeHoleCt ct))
                                    $ tcPluginIO . hPutStrLn stderr
                                    $ "[EqSat] Solved (SlottedEGraph higher-order): "
                                        ++ showSDocUnsafe (ppr lhs <+> text "~" <+> ppr rhs)
                                let co = mkUnivCo (PluginProv "dependent-eqsat:slotted-ho") [] Nominal lhs rhs
                                pure [(evCoercion co, ct)]
                            else pure []
            _ -> pure []

    -- First-order goals: Stage 1 (Data.CFTA.EGraph) + Stage 2 (Data.CFTA.EGraph.Proof).
    solveFirstOrder cand lhs rhs =
        case translateGround tbl0 lhs of
            Nothing -> pure []
            Just (tL, tbl1) -> case translateGround tbl1 rhs of
                Nothing -> pure []
                Just (tR, tbl2) -> do
                    let (cL, g1) = addTermWith viewSorted tL (emptyEGraph :: EGraph SortSym EqSym)
                        (cR, g2) = addTermWith viewSorted tR g1
                        (_, rep) = saturateUntilEqual (eqLimits opts) fastRules cL cR g2
                    if reportStop rep /= Equal
                        then pure []
                        else do
                            let (nL, pg1) = addProofTermWith viewSorted tL (emptyProofEGraph :: ProofEGraph RuleSource SortSym EqSym)
                                (nR, pg2) = addProofTermWith viewSorted tR pg1
                                (pg3, rep2) = saturateUntilEqualWithProof (eqLimits opts) proofRulesList nL nR pg2
                            case (reportStop rep2, explain pg3 nL nR) of
                                (Equal, Just pt) -> dischargeWithProof tbl2 cand pt
                                _ -> pure []

    dischargeWithProof tbl cand pt = case cand of
        ExplicitProofCand ct cls k lhs rhs ->
            case mbEnv of
                Nothing -> pure []
                Just env -> do
                    mbCore <- unsafeTcPluginTcM (compileProofToCore env tbl k lhs rhs pt)
                    case mbCore of
                        Just coreProof -> do
                            when (eqTrace opts && not (isSpeculativeHoleCt ct)) $
                                emitTrace tbl cand "ZeroUnivCo CoreProof (EqSatProof)" pt
                            let dictExpr = wrapEqSatProofDict cls k lhs rhs coreProof
                            pure [(EvExpr dictExpr, ct)]
                        Nothing -> pure []
        BareNominalCand ct lhs rhs ->
            case compileProofCoercion tbl lhs rhs pt of
                Just (PureSystemFC co) -> do
                    when (eqTrace opts && not (isSpeculativeHoleCt ct)) $
                        emitTrace tbl cand "PureSystemFC" pt
                    pure [(evCoercion co, ct)]
                Just (WithPluginProv co _)
                    | not (eqStrictFC opts) -> do
                        when (eqTrace opts && not (isSpeculativeHoleCt ct)) $
                            emitTrace tbl cand "PluginProv (EqSatLaw)" pt
                        pure [(evCoercion co, ct)]
                _ -> pure []

emitTrace :: SymTable -> CandidateGoal -> String -> ProofTree RuleSource SortSym EqSym -> TcPluginM ()
emitTrace tbl cand mode pt =
    tcPluginIO $ do
        let (lhs, rhs) = candEndpoints cand
            showSym s = fromMaybe (show s) (Map.lookup s (stPretty tbl))
            header =
                "[EqSat] Solved ("
                    ++ mode
                    ++ ", "
                    ++ show (proofSize pt)
                    ++ " steps): "
                    ++ showSDocUnsafe (ppr lhs <+> text "~" <+> ppr rhs)
        hPutStrLn stderr header
        hPutStrLn stderr (prettyProof ruleSourceLabel showSym pt)

-- ---------------------------------------------------------------------------
-- HoleFitPlugin: synthesize standalone surface Haskell proofs from ProofTree
-- ---------------------------------------------------------------------------

{- Note [Surface proof synthesis in HoleFitPlugin]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
When a module enables @-fplugin=Dependent.Plugin.EqSat@ and leaves a typed hole
@_@ whose expected type is an equality @lhs :~: rhs@ or a dependent transport
(@F lhs -> F rhs@, or @F rhs@ with a matching local @v :: F lhs@ in scope),
'runEqSatHoleFit' runs the same two-stage equality saturation and proof
extraction ('Data.CFTA.EGraph' + 'Data.CFTA.EGraph.Proof') against in-scope
Givens, reachable closed type-family ('SourceTable') axioms, plain in-scope
@foreach ... -> l :~: r@ lemmas, and @EqSatLaw@ bindings.

Each 'SrcVerifiedLaw' leaf in the extracted 'ProofTree' is rendered into a
surface Haskell application using lexical names verified against the hole's
'LocalRdrEnv', then unpacked with @case (...) of { (Refl, ...) -> ... }@. Once
inserted over @_@, the resulting expression uses only @Refl@ and the named
lemmas: GHC's own solver discharges reflexivity, symmetry, transitivity,
congruence, and 'SourceTable' reductions with zero 'UnivCo' and no remaining
plugin dependency.
-}

data HoleState = HoleState
    { hsCands :: ![HoleFitCandidate]
    , hsPassIdx :: !Int
    }

data HoleGoal
    = HoleGoalEq !Type !Type
    | HoleGoalCastFun !Type !Type
    | HoleGoalCastLocal !String !Type !Type

mkEqSatHoleFitPlugin :: [CommandLineOption] -> HoleFitPluginR
mkEqSatHoleFitPlugin rawOpts =
    let opts = either (const defaultEqSatOpts) id (parseEqSatOpts rawOpts)
     in HoleFitPluginR
            { hfPluginInit = newTcRef (HoleState [] 0)
            , hfPluginRun = \ref ->
                HoleFitPlugin
                    { candPlugin = \_ cands -> do
                        updTcRef ref (\_ -> HoleState cands 0)
                        pure cands
                    , fitPlugin = runEqSatHoleFit opts ref
                    }
            , hfPluginStop = \_ -> pure ()
            }

runEqSatHoleFit :: EqSatOpts -> TcRef HoleState -> TypedHole -> [HoleFit] -> TcM [HoleFit]
runEqSatHoleFit opts ref typedHole fits
    | Just (Hole{hole_sort = ExprHole _, hole_loc = hLoc, hole_ty = rawHoleTy}) <- th_hole typedHole = do
        st <- readTcRef ref
        writeTcRef ref st{hsPassIdx = hsPassIdx st + 1}
        dflags <- getDynFlags
        let isValidPass = case refLevelHoleFits dflags of
                Just n | n >= 0 -> hsPassIdx st >= 1
                _ -> True
        if not isValidPass
            then pure fits
            else do
                let goalTy = coreFullView rawHoleTy
                if hasCoercionHole goalTy || any isMetaTyVar (tyCoVarsOfTypeList goalTy)
                    then pure fits
                    else do
                        let lclEnv = ctLocEnv hLoc
                            lclRdr = ctl_rdr lclEnv
                            localIds = collectHoleLocals lclEnv (hsCands st)
                        case classifyHoleGoal localIds goalTy of
                            Nothing -> pure fits
                            Just hGoal -> do
                                mbExpr <- synthesizeHoleProof opts typedHole hLoc lclRdr localIds hGoal
                                case mbExpr of
                                    Nothing -> pure fits
                                    Just exprStr ->
                                        -- Guard against GHC e45530b2f9's missing TcTvBndr case in
                                        -- tcCheckExprHoleFit's binder_tys (fixed in Wave 12).
                                        let hasTvBndr = any (\case { TcTvBndr{} -> True; _ -> False }) (ctl_bndrs lclEnv)
                                         in if hasTvBndr
                                                then do
                                                    when (eqTrace opts) $
                                                        liftIO $
                                                            hPutStrLn stderr ("[EqSat-Hole] Synthesized RawHoleFit (TcTvBndr fallback): " ++ exprStr)
                                                    pure (RawHoleFit (text exprStr) : fits)
                                                else case parseHoleExprPs dflags exprStr of
                                                    Nothing -> pure fits
                                                    Just psExpr -> do
                                                        mbFit <- tcCheckPsExprHoleFit typedHole psExpr
                                                        case mbFit of
                                                            Nothing -> pure fits
                                                            Just ehf -> do
                                                                when (eqTrace opts) $
                                                                    liftIO $
                                                                        hPutStrLn stderr ("[EqSat-Hole] Verified ExprHoleFit: " ++ showSDocUnsafe (ppr (ehfExpr ehf)))
                                                                let ehf' = ehf{ehfDoc = Just [mkGeneratedHsDocStringGhc "synthesized by Dependent.Plugin.EqSat"]}
                                                                pure (ExprHoleFit ehf' : fits)
    | otherwise = pure fits

parseHoleExprPs :: DynFlags -> String -> Maybe (LHsExpr GhcPs)
parseHoleExprPs dflags str =
    let opts = initParserOpts dflags
        loc = mkRealSrcLoc (fsLit "<eqsat-hole-fit>") 1 1
        buf = stringToStringBuffer str
        pState = initParserState opts buf loc
     in case unP (parseExpression >>= \ecp -> runPV (unECP ecp)) pState of
            POk _ expr -> Just expr
            PFailed _ -> Nothing

collectHoleLocals :: CtLocEnv -> [HoleFitCandidate] -> [Id]
collectHoleLocals lclEnv cands =
    nubBy
        (\a b -> idName a == idName b)
        ( [i | IdHFCand i <- cands, not (isUnderscore (nameOccName (idName i)))]
            ++ [b | TcIdBndr b _ <- ctl_bndrs lclEnv, not (isUnderscore (nameOccName (idName b)))]
        )

classifyHoleGoal :: [Id] -> Type -> Maybe HoleGoal
classifyHoleGoal localIds goalTy =
    case coreFullView goalTy of
        TyConApp tc args
            | getOccString tc `elem` [":~:", ":~~:"]
            , rhs : lhs : _ <- reverse args
            , typeKind lhs `tcEqType` typeKind rhs ->
                Just (HoleGoalEq lhs rhs)
        FunTy{ft_arg = argTy, ft_res = resTy}
            | Just (lhs, rhs) <- diffSingleTyArg argTy resTy ->
                Just (HoleGoalCastFun lhs rhs)
        _ ->
            case mapMaybe matchLocal localIds of
                (vName, lhs, rhs) : _ -> Just (HoleGoalCastLocal vName lhs rhs)
                [] -> Nothing
  where
    matchLocal v = do
        (lhs, rhs) <- diffSingleTyArg (idType v) goalTy
        pure (getOccString v, lhs, rhs)

-- | Match two applications of the same 'TyCon' that differ in exactly one argument position.
diffSingleTyArg :: Type -> Type -> Maybe (Type, Type)
diffSingleTyArg ty1 ty2 = do
    (tc1, args1) <- splitTyConApp_maybe (coreFullView ty1)
    (tc2, args2) <- splitTyConApp_maybe (coreFullView ty2)
    guard (tc1 == tc2 && length args1 == length args2)
    case [(a, b) | (a, b) <- zip args1 args2, not (a `tcEqType` b)] of
        [(lhs, rhs)]
            | typeKind lhs `tcEqType` typeKind rhs -> Just (lhs, rhs)
        _ -> Nothing

holeGoalEndpoints :: HoleGoal -> (Type, Type)
holeGoalEndpoints = \case
    HoleGoalEq l r -> (l, r)
    HoleGoalCastFun l r -> (l, r)
    HoleGoalCastLocal _ l r -> (l, r)

synthesizeHoleProof ::
    EqSatOpts ->
    TypedHole ->
    CtLoc ->
    LocalRdrEnv ->
    [Id] ->
    HoleGoal ->
    TcM (Maybe String)
synthesizeHoleProof opts typedHole hLoc lclRdr localIds hGoal = do
    let (lhs, rhs) = holeGoalEndpoints hGoal
    if hasHigherOrderBinder lhs || hasHigherOrderBinder rhs
        then pure Nothing
        else do
            tcgEnv <- getGblEnv
            rdrEnv <- getGlobalRdrEnv
            let homeMod = tcg_mod tcgEnv
                selfOccs = collectSelfOccs hLoc typedHole
                (givenRules, givenTys, tbl1) = harvestImplicGivens emptySymTable (th_implics typedHole)
            (lawRules, lawSeeds, tbl2) <- harvestHoleLaws homeMod selfOccs rdrEnv localIds tbl1
            let (axiomRules, tbl3) = harvestAxioms (eqMaxTyCons opts) tbl2 (lhs : rhs : givenTys ++ lawSeeds)
                allHarvested = givenRules ++ axiomRules ++ lawRules
                fastRules = concatMap hrFastRules allHarvested
                proofRulesList = concatMap hrProofRules allHarvested
            case translateGround tbl3 lhs of
                Nothing -> pure Nothing
                Just (tL, tbl4) -> case translateGround tbl4 rhs of
                    Nothing -> pure Nothing
                    Just (tR, tbl5) -> do
                        let (cL, g1) = addTermWith viewSorted tL (emptyEGraph :: EGraph SortSym EqSym)
                            (cR, g2) = addTermWith viewSorted tR g1
                            (_, rep) = saturateUntilEqual (eqLimits opts) fastRules cL cR g2
                        if reportStop rep /= Equal
                            then pure Nothing
                            else do
                                let (nL, pg1) =
                                        addProofTermWith
                                            viewSorted
                                            tL
                                            (emptyProofEGraph :: ProofEGraph RuleSource SortSym EqSym)
                                    (nR, pg2) = addProofTermWith viewSorted tR pg1
                                    (pg3, rep2) = saturateUntilEqualWithProof (eqLimits opts) proofRulesList nL nR pg2
                                case (reportStop rep2, explain pg3 nL nR) of
                                    (Equal, Just pt) -> renderHoleProof lclRdr localIds tbl5 hGoal pt
                                    _ -> pure Nothing

collectSelfOccs :: CtLoc -> TypedHole -> OccSet
collectSelfOccs hLoc typedHole =
    mkOccSet (sigOccs ++ enclOcc)
  where
    lclEnv = ctLocEnv hLoc
    bndrOcc = \case
        TcIdBndr b tl -> Just (nameOccName (idName b), tl)
        TcIdBndr_ExpType nm _ tl -> Just (nameOccName nm, tl)
        TcTvBndr _ _ -> Nothing
    allIdBndrs = mapMaybe bndrOcc (ctl_bndrs lclEnv)
    notTopOccs = [occ | (occ, tl) <- allIdBndrs, not (isTopLevel tl)]
    enclOcc = case reverse notTopOccs of
        occ : _ -> [occ]
        [] -> [occ | (occ, _) : _ <- [allIdBndrs]]
    sigOccs =
        [ nameOccName fnNm
        | imp <- th_implics typedHole
        , SigSkol uctxt _ _ <- [ic_info imp]
        , Just fnNm <- [isSigMaybe uctxt]
        ]

harvestImplicGivens :: SymTable -> [Implication] -> ([HarvestedRule], [Type], SymTable)
harvestImplicGivens tbl0 implics =
    foldl' step ([], [], tbl0) (zip [0 :: Int ..] allEvs)
  where
    allEvs = concatMap ic_given implics
    step acc (idx, ev) =
        let predTy = varType ev
            eqs = case classifyPredType predTy of
                EqPred NomEq l r
                    | typeKind l `tcEqType` typeKind r
                    , not (l `tcEqType` r) ->
                        [(l, r)]
                ClassPred cls args
                    | getOccString cls `elem` ["~", "~~"]
                    , r : l : _ <- reverse args
                    , typeKind l `tcEqType` typeKind r
                    , not (l `tcEqType` r) ->
                        [(l, r)]
                _ -> []
         in foldl' (addOne idx) acc eqs
    addOne idx (hrs, seeds, tbl) (l, r) =
        case translatePattern emptyVarSet tbl l of
            Nothing -> (hrs, seeds, tbl)
            Just (pL, tbl1) -> case translatePattern emptyVarSet tbl1 r of
                Nothing -> (hrs, seeds, tbl)
                Just (pR, tbl2) ->
                    let hr = mkBidirectional (SrcGiven ("hg" ++ show idx) (mkNomReflCo l)) True ([], l, r) pL pR
                     in (hr : hrs, l : r : seeds, tbl2)

harvestHoleLaws ::
    Module ->
    OccSet ->
    GlobalRdrEnv ->
    [Id] ->
    SymTable ->
    TcM ([HarvestedRule], [Type], SymTable)
harvestHoleLaws homeMod selfOccs rdrEnv localIds tbl0 = do
    let gblValNames = [greName gre | gre <- globalRdrEnvElts rdrEnv, isValName (greName gre)]
        hasUnEqSatLaw = any (\gre -> getOccString (greName gre) == "unEqSatLaw") (globalRdrEnvElts rdrEnv)
        lawTcNames = [greName gre | gre <- globalRdrEnvElts rdrEnv, getOccString (greName gre) == "EqSatLaw"]
    mbLawTc <- case lawTcNames of
        nm : _ -> Just <$> tcLookupTyCon nm
        [] -> pure Nothing
    gblIds <- catMaybesM (map tcLookupIdMaybe gblValNames)
    let allIds = nubBy (\a b -> idName a == idName b) (localIds ++ gblIds)
        usableIds = filter isUsableLawId allIds
        (plainHrs, plainSeeds, tbl1) = foldl' addPlainLaw ([], [], tbl0) usableIds
        (wrapHrs, wrapSeeds, tbl2) = case mbLawTc of
            Just lawTc | hasUnEqSatLaw -> foldl' (addWrappedLaw lawTc) ([], [], tbl1) usableIds
            _ -> ([], [], tbl1)
    pure (plainHrs ++ wrapHrs, plainSeeds ++ wrapSeeds, tbl2)
  where
    catMaybesM [] = pure []
    catMaybesM (act : rest) = do
        mb <- act
        xs <- catMaybesM rest
        pure (maybe xs (: xs) mb)

    reservedNames :: [String]
    reservedNames =
        ["undefined", "error", "errorWithoutStackTrace", "unsafeCoerce", "eqSat", "liquid", "checkObsEq", "Refl", "sym", "trans", "cong"]

    isSelf nm =
        (isNothing (nameModule_maybe nm) || nameModule_maybe nm == Just homeMod)
            && (nameOccName nm `elemOccSet` selfOccs)

    isUsableLawId ident =
        let nm = idName ident
            occStr = getOccString ident
         in not (isSelf nm)
                && not (isUnderscore (nameOccName nm))
                && occStr `notElem` reservedNames

    addPlainLaw acc@(hrs, seeds, tbl) ident =
        case peelLawProp [] (idType ident) of
            Nothing -> acc
            Just (innerBndrs, lhs, rhs)
                | not (typeKind lhs `tcEqType` typeKind rhs) -> acc
                | lhs `tcEqType` rhs -> acc
                | otherwise ->
                    let eqFVs = tyCoVarsOfType lhs `unionVarSet` tyCoVarsOfType rhs
                        termVars = [v | LBTerm _ v <- innerBndrs]
                     in if not (all (`elemVarSet` eqFVs) termVars)
                            then acc
                            else
                                let pvs = map lawBinderVar innerBndrs
                                    patSet = mkVarSet pvs
                                    meta =
                                        LawMeta
                                            { lmName = getOccString ident
                                            , lmId = ident
                                            , lmPropTy = idType ident
                                            , lmOuterBinders = []
                                            , lmInnerBinders = innerBndrs
                                            , lmIsWrapped = False
                                            }
                                 in case translatePattern patSet tbl lhs of
                                        Nothing -> acc
                                        Just (pL, tbl1) -> case translatePattern patSet tbl1 rhs of
                                            Nothing -> acc
                                            Just (pR, tbl2)
                                                | isBareVar pL && isBareVar pR -> acc
                                                | otherwise ->
                                                    let hr = mkBidirectional (SrcVerifiedLaw meta) True (pvs, lhs, rhs) pL pR
                                                     in (hr : hrs, lhs : rhs : seeds, tbl2)

    addWrappedLaw lawTc acc@(hrs, seeds, tbl) ident =
        case peelEqSatLaw lawTc (idType ident) of
            Nothing -> acc
            Just (outerBndrs, propTy, innerBndrs, lhs, rhs)
                | not (typeKind lhs `tcEqType` typeKind rhs) -> acc
                | lhs `tcEqType` rhs -> acc
                | otherwise ->
                    let pvs = map lawBinderVar (outerBndrs ++ innerBndrs)
                        patSet = mkVarSet pvs
                        meta =
                            LawMeta
                                { lmName = getOccString ident
                                , lmId = ident
                                , lmPropTy = propTy
                                , lmOuterBinders = outerBndrs
                                , lmInnerBinders = innerBndrs
                                , lmIsWrapped = True
                                }
                     in case translatePattern patSet tbl lhs of
                            Nothing -> acc
                            Just (pL, tbl1) -> case translatePattern patSet tbl1 rhs of
                                Nothing -> acc
                                Just (pR, tbl2)
                                    | isBareVar pL && isBareVar pR -> acc
                                    | otherwise ->
                                        let hr = mkBidirectional (SrcVerifiedLaw meta) True (pvs, lhs, rhs) pL pR
                                         in (hr : hrs, lhs : rhs : seeds, tbl2)

renderHoleProof ::
    LocalRdrEnv ->
    [Id] ->
    SymTable ->
    HoleGoal ->
    ProofTree RuleSource SortSym EqSym ->
    TcM (Maybe String)
renderHoleProof lclRdr localIds tbl hGoal pt = do
    let leaves = collectLawLeaves pt
    mbCalls <- traverse (\(_, lm, varSubst) -> renderLawCall lclRdr localIds tbl lm varSubst) leaves
    case sequence mbCalls of
        Nothing -> pure Nothing
        Just rawCalls -> do
            let calls = nub rawCalls
                isDirectForwardLeaf = case pt of
                    PRule (SrcVerifiedLaw _) Forward _ _ _ _ -> True
                    _ -> False
            pure $ Just $ case (hGoal, calls) of
                (HoleGoalEq _ _, []) -> "Refl"
                (HoleGoalEq _ _, [c1])
                    | isDirectForwardLeaf -> c1
                    | otherwise -> "case " ++ c1 ++ " of { Refl -> Refl }"
                (HoleGoalEq _ _, cs) ->
                    "case ("
                        ++ intercalate ", " cs
                        ++ ") of { ("
                        ++ intercalate ", " (replicate (length cs) "Refl")
                        ++ ") -> Refl }"
                (HoleGoalCastFun _ _, []) -> "\\x -> x"
                (HoleGoalCastFun _ _, [c1]) -> "\\x -> case " ++ c1 ++ " of { Refl -> x }"
                (HoleGoalCastFun _ _, cs) ->
                    "\\x -> case ("
                        ++ intercalate ", " cs
                        ++ ") of { ("
                        ++ intercalate ", " (replicate (length cs) "Refl")
                        ++ ") -> x }"
                (HoleGoalCastLocal vName _ _, []) -> vName
                (HoleGoalCastLocal vName _ _, [c1]) -> "case " ++ c1 ++ " of { Refl -> " ++ vName ++ " }"
                (HoleGoalCastLocal vName _ _, cs) ->
                    "case ("
                        ++ intercalate ", " cs
                        ++ ") of { ("
                        ++ intercalate ", " (replicate (length cs) "Refl")
                        ++ ") -> "
                        ++ vName
                        ++ " }"

renderLawCall ::
    LocalRdrEnv ->
    [Id] ->
    SymTable ->
    LawMeta ->
    Map.Map String (Term EqSym) ->
    TcM (Maybe String)
renderLawCall lclRdr localIds tbl lm varSubst = do
    let headStr =
            let nm = formatIdent (lmName lm)
             in if lmIsWrapped lm then "unEqSatLaw " ++ nm else nm
        termBinders = [(vis, v) | LBTerm vis v <- lmOuterBinders lm ++ lmInnerBinders lm]
    mbArgs <- traverse renderArg termBinders
    pure ((\args -> unwords (headStr : concat args)) <$> sequence mbArgs)
  where
    renderArg (DepFunInferred, _) = pure (Just [])
    renderArg (vis, v) =
        case Map.lookup (patVarName v) varSubst >>= reconstructType tbl of
            Nothing -> pure Nothing
            Just argTy -> do
                mbStr <- renderTypeAsTerm lclRdr localIds True argTy
                pure $ case (vis, mbStr) of
                    (DepFunVisible, Just s) -> Just [s]
                    (_, Just s) -> Just ["@" ++ s]
                    _ -> Nothing

renderTypeAsTerm :: LocalRdrEnv -> [Id] -> Bool -> Type -> TcM (Maybe String)
renderTypeAsTerm lclRdr localIds needsParens ty0 = case coreFullView ty0 of
    CastTy inner _ -> renderTypeAsTerm lclRdr localIds needsParens inner
    TermVarTy v -> pure (resolveLocalVar lclRdr localIds v)
    TermAppTy f arg -> case resolveLocalVar lclRdr localIds f of
        Nothing -> pure Nothing
        Just fName -> do
            mbArg <- renderTypeAsTerm lclRdr localIds True arg
            pure ((\a -> parensIf needsParens (formatIdent fName ++ " " ++ a)) <$> mbArg)
    LitTy lit -> pure $ case lit of
        NumTyLit n -> Just (show n)
        StrTyLit fs -> Just (show (unpackFS fs))
        CharTyLit c -> Just (show c)
        _ -> Nothing
    TyConApp tc args
        | Just dc <- isPromotedDataCon_maybe tc
        , isVanillaDataCon dc -> do
            let nUniv = length (dataConUnivTyVars dc)
                valTys = drop nUniv args
                dcStr = getOccString dc
            case (dcStr, valTys) of
                ("[]", []) -> pure (Just "[]")
                (":", [h, t]) -> do
                    mh <- renderTypeAsTerm lclRdr localIds True h
                    mt <- renderTypeAsTerm lclRdr localIds True t
                    pure ((\a b -> parensIf needsParens (a ++ " : " ++ b)) <$> mh <*> mt)
                (_, []) -> pure (Just (formatIdent dcStr))
                _ -> do
                    mbVals <- traverse (renderTypeAsTerm lclRdr localIds True) valTys
                    pure ((\vs -> parensIf needsParens (unwords (formatIdent dcStr : vs))) <$> sequence mbVals)
        | "T:" `isPrefixOf` getOccString tc -> do
            let varStr = drop 2 (getOccString tc)
            nm <- lookupOrig (nameModule (tyConName tc)) (mkVarOcc varStr)
            mbFun <- tcLookupIdMaybe nm
            case mbFun of
                Nothing -> pure Nothing
                Just funId -> do
                    mbValArgs <- collectFunValueArgs lclRdr localIds (idType funId) args
                    pure (renderFunApp needsParens varStr <$> mbValArgs)
    _ -> pure Nothing

collectFunValueArgs :: LocalRdrEnv -> [Id] -> Type -> [Type] -> TcM (Maybe [String])
collectFunValueArgs _ _ _ [] = pure (Just [])
collectFunValueArgs lclRdr localIds funTy (a : as) = case coreFullView funTy of
    ForAllTy _ b body ->
        let body' = substTyWith [binderVar b] [a] body
         in collectFunValueArgs lclRdr localIds body' as
    DepFunTy _ _ body -> do
        mbV <- renderTypeAsTerm lclRdr localIds True a
        mbRest <- collectFunValueArgs lclRdr localIds body as
        pure ((:) <$> mbV <*> mbRest)
    FunTy{ft_res = res} -> do
        mbV <- renderTypeAsTerm lclRdr localIds True a
        mbRest <- collectFunValueArgs lclRdr localIds res as
        pure ((:) <$> mbV <*> mbRest)
    _ -> pure Nothing

resolveLocalVar :: LocalRdrEnv -> [Id] -> Id -> Maybe String
resolveLocalVar lclRdr localIds v =
    case [getOccString b | b <- localIds, idUnique b == idUnique v, not (isUnderscore (nameOccName (idName b)))] of
        s : _ -> Just s
        [] ->
            case [getOccString nm | nm <- localRdrEnvElts lclRdr, nameUnique nm == idUnique v, not (isUnderscore (nameOccName nm))] of
                s : _ -> Just s
                [] ->
                    case lookupLocalRdrOcc lclRdr (nameOccName (idName v)) of
                        Just nm | not (isUnderscore (nameOccName nm)) -> Just (getOccString nm)
                        _ -> Nothing

renderFunApp :: Bool -> String -> [String] -> String
renderFunApp needsParens fnStr args
    | isOperatorStr fnStr, [a, b] <- args = parensIf needsParens (a ++ " " ++ fnStr ++ " " ++ b)
    | null args = formatIdent fnStr
    | otherwise = parensIf needsParens (unwords (formatIdent fnStr : args))

isOperatorStr :: String -> Bool
isOperatorStr [] = False
isOperatorStr (c : _) = not (isAlpha c || c == '_')

formatIdent :: String -> String
formatIdent s
    | isOperatorStr s && s /= "[]" = "(" ++ s ++ ")"
    | otherwise = s

parensIf :: Bool -> String -> String
parensIf True s = "(" ++ s ++ ")"
parensIf False s = s
