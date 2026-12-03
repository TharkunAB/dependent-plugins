{-# LANGUAGE LambdaCase #-}

{- |
Module      : Dependent.Plugin.OTT
Description : Reflection-free OTT typeEvalPlugin and TcPlugin for Dependent Haskell
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Reflection-free GHC type-evaluation and typechecker plugin for "Dependent.OTT".

= Reflection-free design (not Nuprl/ETT)

This plugin does __not__ perform equality reflection. An observational
equality proof @x :~=: y@ never produces a judgmental equality @x ~# y@ or
@p x ~# p y@ (@:~:@) in GHC's constraint solver.

= Capabilities

1. @typeEvalPlugin@ (open type-level computation rules, lint-validated by
   GHC's @validateTypeEvalPluginRewrite@):
   * Reduces stuck @ObsEqRep (T ...) (C1 xs) (C2 ys)@ for arbitrary
     user-defined vanilla algebraic datatypes @T@ without manual @type instance@
     boilerplate. Matching constructors reduce to the conjunction of field
     'Dependent.OTT.:~=:' types (or @()@ for nullary constructors); distinct
     constructors reduce to 'Data.Void.Void'.
   * Reduces stuck @ObsEqRep Type A B@ on generative type constructors and
     function arrows.
   * Reduces type-level 'Dependent.OTT.Coe':
     - Canonical ground types: @Coe p x ==> x@ for concrete nullary algebraic
       types (@Bool@, @Nat@, @()@, @Ordering@, @Void@, etc.) — never for open
       type variables.
     - Pairs: @Coe p '(x, y) ==> '(Coe (CoeFst p) x, Coe (CoeSnd p) y)@.
     - Containers: @Maybe@, lists, and @Either@ structural reduction.

2. @tcPlugin@ (@tcPluginSolve@):
   * Discharges @SProp@-like proof irrelevance / UIP (@[W] ObsUip p q@ and
     bare @[W] p ~# q@ across the closed @ObsProp@ fragment: @x :~=: y@,
     @ObsEqRep a x y@, @()@, @Void@, tuples of @ObsProp@, and functions
     returning @ObsProp@).
   * Discharges explicit term-level eliminators (@[W] ObsCoe a b@ and
     @[W] ObsTransport p x y@) as strict functions that deeply force
     structural proof witnesses before performing a @Representational@ cast —
     never exposing @~#@ or @:~:@.

= POPL 2006 moral contract

Automatic reductions, proof-irrelevance coercions, and term-level eliminators
follow Danielsson, Hughes, Jansson, and Gibbons (/Fast and Loose Reasoning is
Morally Correct/, POPL 2006). Every function symbol referenced in reduced or
transported terms is checked against GHC totality metadata
('GHC.Types.Totality.TotalityInfo') via @tec_lookup_totality@ (in
@typeEvalPlugin@) and @totalityInfo@ (in @tcPlugin@):

* Functions marked @VerdictNotTotal@ are always rejected.
* Default @moral@ mode accepts @VerdictTotal@, @VerdictUnknown@, and
  @TotalityUnchecked@. An unknown verdict records that GHC could not verify
  totality.
* @strict-total@ mode rejects @VerdictUnknown@ and requires @VerdictTotal@ on
  imported function symbols, with @VerdictTotalAssuming@ allowed by
  @allow-assuming@.
-}
module Dependent.Plugin.OTT (
    plugin,
    TotalityPolicy (..),
    OttPluginOpts (..),
    defaultOttPluginOpts,
    parseOttPluginOpts,
) where

import Control.Concurrent.MVar (readMVar)
import Control.Monad (when)
import Data.Char (isSpace)
import Data.List (isPrefixOf)
import System.IO (hPutStrLn, stderr)

import GHC.Core.Class (Class, classTyCon)
import GHC.Core.Multiplicity (scaledThing)
import GHC.Core.Predicate (EqRel (NomEq), Pred (ClassPred, EqPred), classifyPredType)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Rep (Type (..), UnivCoProvenance (..))
import GHC.Iface.Env (lookupOrig)
import GHC.Plugins hiding (TcPlugin, msg, (<>))
import GHC.Tc.Plugin (
    TcPluginM,
    findImportedModule,
    tcLookupClass,
    tcLookupDataCon,
    tcLookupTyCon,
    tcPluginIO,
    unsafeTcPluginTcM,
 )
import GHC.Tc.Types (
    TcGblEnv (..),
    TcM,
    TcPlugin (..),
    TcPluginSolveResult (..),
 )
import GHC.Tc.Types.Constraint (Ct, ctPred)
import GHC.Tc.Types.Evidence (EvBindsVar, EvTerm (..), evCoercion)
import GHC.Tc.Utils.Env (TyThing (ATyCon, AnId), tcLookupGlobal, tcLookupIdMaybe)
import GHC.Tc.Utils.Monad (getGblEnv, tryTcDiscardingErrs)
import GHC.Types.Name.Cache (NameCache (nsNames), lookupOrigNameCache)
import GHC.Unit.Finder qualified as Finder

{- Note [POPL 2006 moral contract and totality gating]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Observational equality in Haskell cannot prevent a caller from observing the
difference between @undefined :: a -> b@ and @\\x -> undefined :: a -> b@ via
@seq@. Following Danielsson, Hughes, Jansson, and Gibbons (POPL 2006),
"Dependent.Plugin.OTT" treats observational equality as morally sound over
total, finite terms and guards every automatic reduction and coercion with
totality checks:

  * In @typeEvalPlugin@, every referenced function 'Name' is checked via
    @tec_lookup_totality@.
  * In @tcPlugin@, every referenced 'Id' is checked via @totalityInfo@.
  * Any referenced function carrying @TotalityFun (VerdictNotTotal _ _)@ is
    rejected unconditionally in both @moral@ and @strict-total@ modes.
  * In @strict-total@ mode, reject @VerdictUnknown@ because GHC could not
    verify totality. Imported functions must carry @TotalityFun (VerdictTotal _)@.
    @allow-assuming@ also permits @VerdictTotalAssuming@.
  * In default @moral@ mode, accept @VerdictUnknown@ and @TotalityUnchecked@.
    This keeps ordinary @base@ primitives and same-module definitions usable.
    GHC checks the totality of same-module definitions after typechecking.
-}

{- Note [Split between typeEvalPlugin and tcPlugin in OTT]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC's @typeEvalPlugin@ hook runs as a fallback in the family rewriter whenever
a saturated nominal type-family application has no matching native @type
instance@, and validates every returned @(Coercion, Type)@ with
@validateTypeEvalPluginRewrite@ (role, endpoints, kind equality, lexical scope,
and fuel budget).

Accordingly:
  * All open type-level computation rules ('ObsEqRep' on arbitrary user ADTs
    and @Type@, plus 'Coe' regularity and structural reductions) run in
    @typeEvalPlugin@. Built-in @type instance ObsEqRep@ declarations always run
    first without plugin overhead.
  * Constraint-level reasoning ('ObsUip', bare SProp proof irrelevance on
    'Dependent.OTT.:~=:' proofs, and reflection-free explicit term-level
    eliminators 'ObsCoe' and 'ObsTransport') runs in @tcPluginSolve@.
    Observational equalities are never reflected into @~#@ or @:~:@.
-}

-- | Totality policy governing automatic observational reductions and coercions.
data TotalityPolicy
    = -- | Reject @VerdictNotTotal@. Accept @VerdictUnknown@ and @TotalityUnchecked@.
      PolicyMoral
    | -- | Reject @VerdictUnknown@ and require @VerdictTotal@ on imported function symbols.
      PolicyStrictTotal
    deriving (Eq, Show)

-- | Parsed options for "Dependent.Plugin.OTT".
data OttPluginOpts = OttPluginOpts
    { optPolicy :: !TotalityPolicy
    , optAllowAssuming :: !Bool
    , optTrace :: !Bool
    }
    deriving (Eq, Show)

-- | Default plugin configuration (@PolicyMoral@, no @TERMINATING@ assumptions, no trace).
defaultOttPluginOpts :: OttPluginOpts
defaultOttPluginOpts =
    OttPluginOpts
        { optPolicy = PolicyMoral
        , optAllowAssuming = False
        , optTrace = False
        }

-- | Parse @-fplugin-opt=Dependent.Plugin.OTT:...@ options.
parseOttPluginOpts :: [CommandLineOption] -> Either String OttPluginOpts
parseOttPluginOpts rawOpts =
    let tokens = filter (not . null) (concatMap splitComma rawOpts)
     in foldl' step (Right defaultOttPluginOpts) tokens
  where
    splitComma s = case break (== ',') s of
        (h, []) -> [trim h]
        (h, _ : t) -> trim h : splitComma t
    trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace
    step (Left err) _ = Left err
    step (Right o) tok = case tok of
        "moral" -> Right o{optPolicy = PolicyMoral}
        "strict-total" -> Right o{optPolicy = PolicyStrictTotal}
        "allow-assuming" -> Right o{optAllowAssuming = True}
        "trace" -> Right o{optTrace = True}
        _ -> Left ("Unknown Dependent.Plugin.OTT option: " ++ tok)

-- | GHC plugin entry point installing both the OTT @typeEvalPlugin@ and @tcPlugin@.
plugin :: Plugin
plugin =
    defaultPlugin
        { typeEvalPlugin = \opts -> Just (ottTypeEvalPlugin opts)
        , tcPlugin = \opts -> Just (ottTcPlugin opts)
        , pluginRecompile = flagRecompile
        }

resolveOpts :: [CommandLineOption] -> OttPluginOpts
resolveOpts rawOpts = case parseOttPluginOpts rawOpts of
    Right o -> o
    Left _ -> defaultOttPluginOpts

-- ---------------------------------------------------------------------------
-- Part 1: typeEvalPlugin for open ObsEqRep and Coe computation
-- ---------------------------------------------------------------------------

ottTypeEvalPlugin :: [CommandLineOption] -> TypeEvalPlugin
ottTypeEvalPlugin rawOpts =
    let opts = resolveOpts rawOpts
     in TypeEvalPlugin
            { typeEvalPluginInit = \_ -> pure opts
            , typeEvalPluginStep = ottEvalStep
            , typeEvalPluginStop = \_ -> pure ()
            }

ottEvalStep :: OttPluginOpts -> TypeEvalCtx -> Type -> IO TypeEvalResult
ottEvalStep opts ctx lhs =
    case splitTyConApp_maybe (coreFullView lhs) of
        Just (famTc, args)
            | Just origin <- nameModule_maybe (tyConName famTc)
            , moduleNameString (moduleName origin) == "Dependent.OTT" ->
                case occNameString (nameOccName (tyConName famTc)) of
                    "ObsEqRep" -> evalObsEqRep opts ctx origin lhs args
                    "Coe" -> evalCoe opts ctx origin famTc lhs args
                    _ -> pure TypeEvalNoRewrite
        _ -> pure TypeEvalNoRewrite

lookupTyConInMod :: HscEnv -> Module -> String -> IO (Maybe TyCon)
lookupTyConInMod hscEnv modl occ = do
    names <- readMVar (nsNames (hsc_NC hscEnv))
    case lookupOrigNameCache names modl (mkTcOcc occ) of
        Nothing -> pure Nothing
        Just nm -> do
            thing <- lookupType hscEnv nm
            pure $ case thing of
                Just (ATyCon tc) -> Just tc
                _ -> Nothing

lookupVoidTc :: HscEnv -> IO (Maybe TyCon)
lookupVoidTc hscEnv =
    let voidMod = mkModule (stringToUnit "ghc-internal") (mkModuleName "GHC.Internal.Base")
     in lookupTyConInMod hscEnv voidMod "Void"

-- | Evaluate stuck @ObsEqRep tyArg xArg yArg@ on @Type@ or arbitrary user ADTs.
evalObsEqRep :: OttPluginOpts -> TypeEvalCtx -> Module -> Type -> [Type] -> IO TypeEvalResult
evalObsEqRep opts ctx ottMod lhs [tyArg0, xArg0, yArg0] = do
    totOk <- checkTypesTotalityIO opts ctx [tyArg0, xArg0, yArg0]
    case totOk of
        Left reason -> do
            traceIO opts ("typeEvalPlugin declined ObsEqRep (totality): " ++ reason)
            pure TypeEvalNoRewrite
        Right () -> do
            let hscEnv = tec_hsc_env ctx
            mbObsEqTc <- lookupTyConInMod hscEnv ottMod ":~=:"
            mbVoidTc <- lookupVoidTc hscEnv
            case (mbObsEqTc, mbVoidTc) of
                (Just obsEqTc, Just voidTc) ->
                    let tyArg = coreFullView tyArg0
                        xArg = coreFullView xArg0
                        yArg = coreFullView yArg0
                        mbRhs =
                            if tyArg `eqType` liftedTypeKind
                                then reduceObsEqType obsEqTc voidTc xArg yArg
                                else reduceObsEqAdt obsEqTc voidTc tyArg xArg yArg
                     in case mbRhs of
                            Nothing -> pure TypeEvalNoRewrite
                            Just rhs -> do
                                let co = mkUnivCo (PluginProv "dependent-ott-eval") [] Nominal lhs rhs
                                traceIO
                                    opts
                                    ( "typeEvalPlugin ObsEqRep: "
                                        ++ showSDocUnsafe (ppr lhs)
                                        ++ " ==> "
                                        ++ showSDocUnsafe (ppr rhs)
                                    )
                                pure (TypeEvalRewriteTo co rhs)
                _ -> pure TypeEvalNoRewrite
evalObsEqRep _ _ _ _ _ = pure TypeEvalNoRewrite

-- | Structural head reduction for @ObsEqRep Type A B@.
reduceObsEqType :: TyCon -> TyCon -> Type -> Type -> Maybe Type
reduceObsEqType obsEqTc voidTc lhs rhs =
    case (splitFunTy_maybe lhs, splitFunTy_maybe rhs) of
        (Just (_, _, _, a1, r1), Just (_, _, _, a2, r2))
            | tcIsLiftedTypeKind (typeKind a1)
            , tcIsLiftedTypeKind (typeKind r1)
            , tcIsLiftedTypeKind (typeKind a2)
            , tcIsLiftedTypeKind (typeKind r2) ->
                Just $
                    mkBoxedTupleTy
                        [ mkTyConApp obsEqTc [liftedTypeKind, a2, a1]
                        , mkTyConApp obsEqTc [liftedTypeKind, r1, r2]
                        ]
        (Just _, Nothing)
            | Just (tc2, _) <- splitTyConApp_maybe rhs
            , isGenerativeTyCon tc2 Nominal ->
                Just (mkTyConApp voidTc [])
        (Nothing, Just _)
            | Just (tc1, _) <- splitTyConApp_maybe lhs
            , isGenerativeTyCon tc1 Nominal ->
                Just (mkTyConApp voidTc [])
        _ ->
            case (splitTyConApp_maybe lhs, splitTyConApp_maybe rhs) of
                (Just (tc1, args1), Just (tc2, args2))
                    | isGenerativeTyCon tc1 Nominal
                    , isGenerativeTyCon tc2 Nominal ->
                        if tc1 /= tc2
                            then Just (mkTyConApp voidTc [])
                            else
                                if length args1 == length args2
                                    then buildArgConjunction obsEqTc args1 args2
                                    else Nothing
                _ -> Nothing

buildArgConjunction :: TyCon -> [Type] -> [Type] -> Maybe Type
buildArgConjunction obsEqTc args1 args2 = do
    eqs <- traverse mkOne (zip args1 args2)
    pure (conjunctionTy eqs)
  where
    mkOne (a, b) =
        let kA = typeKind a
            kB = typeKind b
         in if kA `eqType` kB && tcIsLiftedTypeKind (typeKind kA)
                then Just (mkTyConApp obsEqTc [kA, a, b])
                else Nothing

-- | Generic structural reduction for user-defined vanilla algebraic datatypes.
reduceObsEqAdt :: TyCon -> TyCon -> Type -> Type -> Type -> Maybe Type
reduceObsEqAdt obsEqTc voidTc tyArg xArg yArg = do
    (tyTc, tyArgs) <- splitTyConApp_maybe tyArg
    if not (isAlgTyCon tyTc) || isTypeFamilyTyCon tyTc
        then Nothing
        else do
            (xTc, xRawArgs) <- splitTyConApp_maybe xArg
            (yTc, yRawArgs) <- splitTyConApp_maybe yArg
            dc1 <- isPromotedDataCon_maybe xTc
            dc2 <- isPromotedDataCon_maybe yTc
            if dataConTyCon dc1 /= tyTc || dataConTyCon dc2 /= tyTc
                then Nothing
                else
                    if dc1 /= dc2
                        then Just (mkTyConApp voidTc [])
                        else
                            if not (isVanillaDataCon dc1)
                                then Nothing
                                else do
                                    let nUniv = length (dataConUnivTyVars dc1)
                                        arity = dataConSourceArity dc1
                                        valArgs1 = drop nUniv xRawArgs
                                        valArgs2 = drop nUniv yRawArgs
                                        fieldTys = map scaledThing (dataConInstOrigArgTys dc1 tyArgs)
                                    if length valArgs1 == arity
                                        && length valArgs2 == arity
                                        && length fieldTys == arity
                                        && all (\ft -> tcIsLiftedTypeKind (typeKind ft)) fieldTys
                                        then
                                            let fieldEqs =
                                                    [ mkTyConApp obsEqTc [ft, a1, a2]
                                                    | (ft, a1, a2) <- zip3 fieldTys valArgs1 valArgs2
                                                    ]
                                             in Just (conjunctionTy fieldEqs)
                                        else Nothing

conjunctionTy :: [Type] -> Type
conjunctionTy [] = unitTy
conjunctionTy [p] = p
conjunctionTy ps = mkBoxedTupleTy ps

{- | Evaluate type-level OTT coercion @Coe a b p x@.

In accordance with real OTT (Altenkirch-McBride-Swierstra 2007;
Pujet-Tabareau 2022), @Coe p x ==> x@ reduces definitionally ONLY for
canonical ground types (nullary algebraic types such as @Bool@, @Nat@,
@()@, @Ordering@, @Void@, @Int@, etc.) — NEVER for an open type variable @a@
or stuck type family.
-}
evalCoe :: OttPluginOpts -> TypeEvalCtx -> Module -> TyCon -> Type -> [Type] -> IO TypeEvalResult
evalCoe opts ctx ottMod coeTc lhs [aTy0, bTy0, pTy0, xTy0] = do
    totOk <- checkTypesTotalityIO opts ctx [aTy0, bTy0, pTy0, xTy0]
    case totOk of
        Left reason -> do
            traceIO opts ("typeEvalPlugin declined Coe (totality): " ++ reason)
            pure TypeEvalNoRewrite
        Right () -> do
            let aTy = coreFullView aTy0
                bTy = coreFullView bTy0
                xTy = coreFullView xTy0
                hscEnv = tec_hsc_env ctx
            -- 1. Canonical ground types: Coe p x ==> x only when a == b is a
            --    concrete nullary algebraic type (never an open TyVarTy or family).
            if aTy `eqType` bTy && isCanonicalGroundType aTy
                then emitCoeRewrite opts lhs xTy "ground"
                else case (splitTyConApp_maybe aTy, splitTyConApp_maybe bTy, splitTyConApp_maybe xTy) of
                    -- 2. Pairs: Coe (a1, b1) (a2, b2) p '(x, y)
                    (Just (tcA, [a1, b1]), Just (tcB, [a2, b2]), Just (xTc, xArgs))
                        | tcA == tcB
                        , Just dc <- isPromotedDataCon_maybe xTc
                        , dc == tupleDataCon Boxed 2
                        , [_, _, x1, x2] <- xArgs -> do
                            mbFst <- lookupTyConInMod hscEnv ottMod "CoeFst"
                            mbSnd <- lookupTyConInMod hscEnv ottMod "CoeSnd"
                            case (mbFst, mbSnd) of
                                (Just fstTc, Just sndTc) ->
                                    let p1 = mkTyConApp fstTc [a1, b1, a2, b2, pTy0]
                                        p2 = mkTyConApp sndTc [a1, b1, a2, b2, pTy0]
                                        c1 = mkTyConApp coeTc [a1, a2, p1, x1]
                                        c2 = mkTyConApp coeTc [b1, b2, p2, x2]
                                        rhs = mkPromotedDataConApp dc [a2, b2, c1, c2]
                                     in emitCoeRewrite opts lhs rhs "pair"
                                _ -> pure TypeEvalNoRewrite
                    -- 3. Maybe: Nothing -> Nothing; Just x -> Just (Coe a b (CoeMaybeElem a b p) x)
                    (Just (tcA, [a1]), Just (tcB, [b1]), Just (xTc, xArgs))
                        | tcA == maybeTyCon
                        , tcB == maybeTyCon
                        , Just dc <- isPromotedDataCon_maybe xTc ->
                            if dc == nothingDataCon
                                then emitCoeRewrite opts lhs (mkPromotedDataConApp nothingDataCon [b1]) "maybe-nothing"
                                else
                                    if dc == justDataCon
                                        then case xArgs of
                                            [_, x1] -> do
                                                mbElem <- lookupTyConInMod hscEnv ottMod "CoeMaybeElem"
                                                case mbElem of
                                                    Just elemTc ->
                                                        let pElem = mkTyConApp elemTc [a1, b1, pTy0]
                                                            c1 = mkTyConApp coeTc [a1, b1, pElem, x1]
                                                            rhs = mkPromotedDataConApp justDataCon [b1, c1]
                                                         in emitCoeRewrite opts lhs rhs "maybe-just"
                                                    Nothing -> pure TypeEvalNoRewrite
                                            _ -> pure TypeEvalNoRewrite
                                        else pure TypeEvalNoRewrite
                    -- 4. Lists: [] -> []; (x ': xs) -> Coe a b (CoeListElem ...) x ': Coe [a] [b] p xs
                    (Just (tcA, [a1]), Just (tcB, [b1]), Just (xTc, xArgs))
                        | tcA == listTyCon
                        , tcB == listTyCon
                        , Just dc <- isPromotedDataCon_maybe xTc ->
                            if dc == nilDataCon
                                then emitCoeRewrite opts lhs (mkPromotedDataConApp nilDataCon [b1]) "list-nil"
                                else
                                    if dc == consDataCon
                                        then case xArgs of
                                            [_, x1, xs1] -> do
                                                mbElem <- lookupTyConInMod hscEnv ottMod "CoeListElem"
                                                case mbElem of
                                                    Just elemTc ->
                                                        let pElem = mkTyConApp elemTc [a1, b1, pTy0]
                                                            cHead = mkTyConApp coeTc [a1, b1, pElem, x1]
                                                            cTail = mkTyConApp coeTc [aTy0, bTy0, pTy0, xs1]
                                                            rhs = mkPromotedDataConApp consDataCon [b1, cHead, cTail]
                                                         in emitCoeRewrite opts lhs rhs "list-cons"
                                                    Nothing -> pure TypeEvalNoRewrite
                                            _ -> pure TypeEvalNoRewrite
                                        else pure TypeEvalNoRewrite
                    -- 5. Either: Left x -> Left (Coe (CoeEitherLeft p) x); Right y -> Right (Coe (CoeEitherRight p) y)
                    (Just (tcA, [a1, b1]), Just (tcB, [a2, b2]), Just (xTc, xArgs))
                        | tcA == tcB
                        , getOccString (tyConName tcA) == "Either"
                        , Just dc <- isPromotedDataCon_maybe xTc ->
                            if getOccString (dataConName dc) == "Left"
                                then case xArgs of
                                    [_, _, x1] -> do
                                        mbLeft <- lookupTyConInMod hscEnv ottMod "CoeEitherLeft"
                                        case mbLeft of
                                            Just leftTc ->
                                                let pLeft = mkTyConApp leftTc [a1, b1, a2, b2, pTy0]
                                                    cLeft = mkTyConApp coeTc [a1, a2, pLeft, x1]
                                                    rhs = mkPromotedDataConApp dc [a2, b2, cLeft]
                                                 in emitCoeRewrite opts lhs rhs "either-left"
                                            Nothing -> pure TypeEvalNoRewrite
                                    _ -> pure TypeEvalNoRewrite
                                else
                                    if getOccString (dataConName dc) == "Right"
                                        then case xArgs of
                                            [_, _, y1] -> do
                                                mbRight <- lookupTyConInMod hscEnv ottMod "CoeEitherRight"
                                                case mbRight of
                                                    Just rightTc ->
                                                        let pRight = mkTyConApp rightTc [a1, b1, a2, b2, pTy0]
                                                            cRight = mkTyConApp coeTc [b1, b2, pRight, y1]
                                                            rhs = mkPromotedDataConApp dc [a2, b2, cRight]
                                                         in emitCoeRewrite opts lhs rhs "either-right"
                                                    Nothing -> pure TypeEvalNoRewrite
                                            _ -> pure TypeEvalNoRewrite
                                        else pure TypeEvalNoRewrite
                    _ -> pure TypeEvalNoRewrite
evalCoe _ _ _ _ _ _ = pure TypeEvalNoRewrite

isCanonicalGroundType :: Type -> Bool
isCanonicalGroundType ty = case splitTyConApp_maybe (coreFullView ty) of
    Just (tc, []) -> isAlgTyCon tc && not (isTypeFamilyTyCon tc)
    _ -> False

emitCoeRewrite :: OttPluginOpts -> Type -> Type -> String -> IO TypeEvalResult
emitCoeRewrite opts lhs rhs label = do
    let co = mkUnivCo (PluginProv ("dependent-ott-coe-" ++ label)) [] Nominal lhs rhs
    traceIO
        opts
        ( "typeEvalPlugin Coe ("
            ++ label
            ++ "): "
            ++ showSDocUnsafe (ppr lhs)
            ++ " ==> "
            ++ showSDocUnsafe (ppr rhs)
        )
    pure (TypeEvalRewriteTo co rhs)

-- ---------------------------------------------------------------------------
-- Part 2: tcPluginSolve (reflection-free SProp UIP + explicit term eliminators)
-- ---------------------------------------------------------------------------

data OttEnv = OttEnv
    { oeObsEqTc :: !TyCon
    , oeObsEqRepTc :: !TyCon
    , oeVoidTc :: !TyCon
    , oeObsCoeCls :: !Class
    , oeObsTransportCls :: !Class
    , oeObsUipCls :: !Class
    , oeReflDc :: !DataCon
    }

data PluginState = PluginState
    { psOpts :: !OttPluginOpts
    , psEnv :: !(Maybe OttEnv)
    }

ottTcPlugin :: [CommandLineOption] -> TcPlugin
ottTcPlugin rawOpts =
    TcPlugin
        { tcPluginInit = initOtt rawOpts
        , tcPluginSolve = solveOtt
        , tcPluginRewrite = \_ -> emptyUFM
        , tcPluginPostTc = \_ -> pure ()
        , tcPluginShutdown = \_ -> pure ()
        }

initOtt :: [CommandLineOption] -> TcPluginM PluginState
initOtt rawOpts = do
    let opts = resolveOpts rawOpts
    found <- findImportedModule (mkModuleName "Dependent.OTT") NoPkgQual
    mbEnv <- case found of
        Finder.Found _ ottMod -> do
            let eqMod = mkModule (stringToUnit "ghc-internal") (mkModuleName "GHC.Internal.Data.Type.Equality")
                baseMod = mkModule (stringToUnit "ghc-internal") (mkModuleName "GHC.Internal.Base")
            obsEqTc <- unsafeTcPluginTcM (lookupOrig ottMod (mkTcOcc ":~=:")) >>= tcLookupTyCon
            obsEqRepTc <- unsafeTcPluginTcM (lookupOrig ottMod (mkTcOcc "ObsEqRep")) >>= tcLookupTyCon
            voidTc <- unsafeTcPluginTcM (lookupOrig baseMod (mkTcOcc "Void")) >>= tcLookupTyCon
            coeCls <- unsafeTcPluginTcM (lookupOrig ottMod (mkTcOcc "ObsCoe")) >>= tcLookupClass
            transCls <- unsafeTcPluginTcM (lookupOrig ottMod (mkTcOcc "ObsTransport")) >>= tcLookupClass
            uipCls <- unsafeTcPluginTcM (lookupOrig ottMod (mkTcOcc "ObsUip")) >>= tcLookupClass
            reflDc <- unsafeTcPluginTcM (lookupOrig eqMod (mkDataOcc "Refl")) >>= tcLookupDataCon
            pure (Just (OttEnv obsEqTc obsEqRepTc voidTc coeCls transCls uipCls reflDc))
        _ -> pure Nothing
    pure (PluginState opts mbEnv)

solveOtt :: PluginState -> EvBindsVar -> [Ct] -> [Ct] -> TcPluginM TcPluginSolveResult
solveOtt _ _ _ [] = pure (TcPluginOk [] [])
solveOtt st _ _ wanteds = case psEnv st of
    Nothing -> pure (TcPluginOk [] [])
    Just env -> do
        solved <- fmap concat (traverse (trySolveWanted st env) wanteds)
        pure (TcPluginOk solved [])

trySolveWanted :: PluginState -> OttEnv -> Ct -> TcPluginM [(EvTerm, Ct)]
trySolveWanted st env ct =
    case classifyPredType (ctPred ct) of
        -- 1. Reflection-free term-level [W] ObsCoe a b
        --    Method: obsCoeFn :: (a :~=: b) -> a -> b
        ClassPred cls [aTy, bTy]
            | cls == oeObsCoeCls env -> do
                totOk <- checkTypesTotalityTc (psOpts st) [aTy, bTy]
                case totOk of
                    Right () -> do
                        let eqTy = mkTyConApp (oeObsEqTc env) [liftedTypeKind, aTy, bTy]
                        fnExpr <- mkStrictCastFun env eqTy aTy bTy "dependent-ott-coe"
                        let ev = buildDictEv cls [aTy, bTy] [fnExpr]
                        traceTcMsg st ("solved ObsCoe: " ++ showSDocUnsafe (ppr aTy <+> text "->" <+> ppr bTy))
                        pure [(ev, ct)]
                    Left msg -> do
                        traceTcMsg st ("rejected ObsCoe (totality): " ++ msg)
                        pure []
        -- 2. Reflection-free term-level [W] ObsTransport p x y
        --    Methods: obsTransportFn :: (x :~=: y) -> p x -> p y
        --             obsTransportSymFn :: (x :~=: y) -> p y -> p x
        ClassPred cls [aTy, pTy, xTy, yTy]
            | cls == oeObsTransportCls env -> do
                totOk <- checkTypesTotalityTc (psOpts st) [aTy, pTy, xTy, yTy]
                case totOk of
                    Right () -> do
                        let eqTy = mkTyConApp (oeObsEqTc env) [aTy, xTy, yTy]
                            px = mkAppTy pTy xTy
                            py = mkAppTy pTy yTy
                        fwdExpr <- mkStrictCastFun env eqTy px py "dependent-ott-transport"
                        symExpr <- mkStrictCastFun env eqTy py px "dependent-ott-transport-sym"
                        let ev = buildDictEv cls [aTy, pTy, xTy, yTy] [fwdExpr, symExpr]
                        traceTcMsg st ("solved ObsTransport: " ++ showSDocUnsafe (ppr px <+> text "<->" <+> ppr py))
                        pure [(ev, ct)]
                    Left msg -> do
                        traceTcMsg st ("rejected ObsTransport (totality): " ++ msg)
                        pure []
        -- 3. Explicit SProp proof irrelevance [W] ObsUip p q
        ClassPred cls [aTy, xTy, yTy, pTy, qTy]
            | cls == oeObsUipCls env -> do
                totOk <- checkTypesTotalityTc (psOpts st) [xTy, yTy, pTy, qTy]
                case totOk of
                    Right () -> do
                        let kObs = mkTyConApp (oeObsEqTc env) [aTy, xTy, yTy]
                            co = mkUnivCo (PluginProv "dependent-ott-uip") [] Nominal pTy qTy
                            ev = buildReflDictEv env cls [aTy, xTy, yTy, pTy, qTy] kObs pTy qTy co
                        traceTcMsg st ("solved ObsUip: " ++ showSDocUnsafe (ppr pTy <+> text "~" <+> ppr qTy))
                        pure [(ev, ct)]
                    Left msg -> do
                        traceTcMsg st ("rejected ObsUip (totality): " ++ msg)
                        pure []
        -- 4. Bare SProp-like proof irrelevance [W] p ~# q ONLY across the
        --    closed observational-proposition fragment (ObsProp):
        --      x :~=: y, ObsEqRep a x y, (), Void, tuples of ObsProp, and
        --      arrows/foreach returning ObsProp.
        --    NEVER reflects x :~=: y into x ~# y or p x ~# p y!
        EqPred NomEq lhs rhs ->
            let k1 = coreFullView (typeKind lhs)
                k2 = coreFullView (typeKind rhs)
             in if k1 `eqType` k2 && isObsPropKind env k1
                    then do
                        totOk <- checkTypesTotalityTc (psOpts st) [k1, lhs, rhs]
                        case totOk of
                            Right () -> do
                                let co = mkUnivCo (PluginProv "dependent-ott-uip") [] Nominal lhs rhs
                                traceTcMsg st ("solved bare SProp UIP: " ++ showSDocUnsafe (ppr lhs <+> text "~#" <+> ppr rhs))
                                pure [(evCoercion co, ct)]
                            Left msg -> do
                                traceTcMsg st ("rejected bare SProp UIP (totality): " ++ msg)
                                pure []
                    else pure []
        _ -> pure []

{- | Build a strict reflection-free term-level coercion function
@\\ (eq :: eqTy) (x :: srcTy) -> <deep-force eq> (Cast x co_R :: dstTy)@.

Deeply forces structural proof representations (nested tuples and inner
@(:~=:)@ witnesses) down to their @()@ / @Void@ leaves before casting, so
passing a nested fake proof such as @MkObsEq (undefined, undefined)@ for
@(Int, Bool) :~=: (Bool, Int)@ diverges safely instead of segfaulting.
For function equality proofs @(f :: a %U -> b) :~=: g@, only the outer closure
can be forced to WHNF.
-}
mkStrictCastFun :: OttEnv -> Type -> Type -> Type -> String -> TcPluginM CoreExpr
mkStrictCastFun env eqTy srcTy dstTy prov = unsafeTcPluginTcM $ do
    uEq <- getUniqueM
    uX <- getUniqueM
    let eqId = mkLocalId (mkSystemVarName uEq (fsLit "eq")) ManyTy eqTy
        xId = mkLocalId (mkSystemVarName uX (fsLit "x")) ManyTy srcTy
        resExpr
            | srcTy `eqType` dstTy = Var xId
            | otherwise =
                Cast (Var xId) (mkUnivCo (PluginProv prov) [] Representational srcTy dstTy)
    body <- deepForceProof env 8 (Var eqId) eqTy dstTy resExpr
    pure (Lam eqId (Lam xId body))

deepForceProof :: OttEnv -> Int -> CoreExpr -> Type -> Type -> CoreExpr -> TcM CoreExpr
deepForceProof env depth expr proofTy resTy cont
    | depth <= 0 = forceWhnf expr proofTy resTy cont
    | otherwise = case splitTyConApp_maybe (coreFullView proofTy) of
        Just (tc, [kTy, lhsTy, rhsTy])
            | tc == oeObsEqTc env
            , Just repTy <- unfoldObsEqRep env kTy lhsTy rhsTy
            , isForceableComposite env repTy -> do
                let co = mkUnivCo (PluginProv "dependent-ott-force") [] Representational proofTy repTy
                deepForceProof env (depth - 1) (Cast expr co) repTy resTy cont
        Just (tc, args)
            | isBoxedTupleTyCon tc
            , length args >= 2 -> do
                let n = length args
                    tupleDc = tupleDataCon Boxed n
                wildU <- getUniqueM
                bUs <- traverse (\_ -> getUniqueM) args
                let wildId = mkLocalId (mkSystemVarName wildU (fsLit "_")) ManyTy proofTy
                    bndrs =
                        [ mkLocalId (mkSystemVarName u (fsLit "p")) ManyTy argTy
                        | (u, argTy) <- zip bUs args
                        ]
                inner <-
                    foldr
                        ( \(b, argTy) accM -> do
                            acc <- accM
                            deepForceProof env (depth - 1) (Var b) argTy resTy acc
                        )
                        (pure cont)
                        (zip bndrs args)
                pure (Case expr wildId resTy [Alt (DataAlt tupleDc) bndrs inner])
        _ -> forceWhnf expr proofTy resTy cont

forceWhnf :: CoreExpr -> Type -> Type -> CoreExpr -> TcM CoreExpr
forceWhnf expr proofTy resTy cont = do
    uWild <- getUniqueM
    let wildId = mkLocalId (mkSystemVarName uWild (fsLit "_")) ManyTy proofTy
    pure (Case expr wildId resTy [Alt DEFAULT [] cont])

unfoldObsEqRep :: OttEnv -> Type -> Type -> Type -> Maybe Type
unfoldObsEqRep env kTy0 lhsTy0 rhsTy0 =
    let kTy = coreFullView kTy0
        lhsTy = coreFullView lhsTy0
        rhsTy = coreFullView rhsTy0
     in if tcIsLiftedTypeKind kTy
            then reduceObsEqType (oeObsEqTc env) (oeVoidTc env) lhsTy rhsTy
            else reduceObsEqAdt (oeObsEqTc env) (oeVoidTc env) kTy lhsTy rhsTy

isForceableComposite :: OttEnv -> Type -> Bool
isForceableComposite env ty = case splitTyConApp_maybe (coreFullView ty) of
    Just (tc, args)
        | isBoxedTupleTyCon tc && length args >= 2 -> True
        | tc == oeObsEqTc env && length args == 3 -> True
    _ -> False

-- | Build a dictionary 'EvTerm' from method expressions.
buildDictEv :: Class -> [Type] -> [CoreExpr] -> EvTerm
buildDictEv cls clsArgs methods =
    let clsDc = tyConSingleDataCon (classTyCon cls)
     in EvExpr (mkCoreApps (Var (dataConWrapId clsDc)) (map Type clsArgs ++ methods))

-- | Build an 'EvTerm' for a single-method class whose sole method has type @lhs :~: rhs@.
buildReflDictEv :: OttEnv -> Class -> [Type] -> Type -> Type -> Type -> Coercion -> EvTerm
buildReflDictEv env cls clsArgs kTy lhs rhs co =
    -- Refl :: forall {k} {a :: k} {b :: k}. (b ~# a) => a :~: b
    let reflExpr = mkCoreConApps (oeReflDc env) [Type kTy, Type lhs, Type rhs, Coercion (mkSymCo co)]
     in buildDictEv cls clsArgs [reflExpr]

{- | Recognise the closed observational-proposition (@ObsProp@) fragment for
@SProp@-like proof irrelevance: @x :~=: y@, @ObsEqRep a x y@, @()@, @Void@,
boxed tuples of @ObsProp@, and functions/@foreach@ returning @ObsProp@.
-}
isObsPropKind :: OttEnv -> Type -> Bool
isObsPropKind env = go
  where
    go ty0 =
        let ty = coreFullView ty0
         in case splitTyConApp_maybe ty of
                Just (tc, [_, _, _])
                    | tc == oeObsEqTc env || tc == oeObsEqRepTc env -> True
                Just (tc, [])
                    | tc == unitTyCon || tc == oeVoidTc env -> True
                Just (tc, args)
                    | isBoxedTupleTyCon tc -> all go args
                _ -> case ty of
                    FunTy _ _ _ _ res -> go res
                    ForAllTy _ _ res -> go res
                    DepFunTy _ _ res -> go res
                    DepDictTy _ res -> go res
                    _ -> False

-- ---------------------------------------------------------------------------
-- Totality checking (typeEvalPlugin IO via tec_lookup_totality + TcM via Id)
-- ---------------------------------------------------------------------------

checkTypesTotalityIO :: OttPluginOpts -> TypeEvalCtx -> [Type] -> IO (Either String ())
checkTypesTotalityIO _ _ [] = pure (Right ())
checkTypesTotalityIO opts ctx (t : ts) = do
    r <- checkTypeTotalityIO opts ctx t
    case r of
        Left err -> pure (Left err)
        Right () -> checkTypesTotalityIO opts ctx ts

checkTypeTotalityIO :: OttPluginOpts -> TypeEvalCtx -> Type -> IO (Either String ())
checkTypeTotalityIO opts ctx = walk
  where
    walk ty = case coreFullView ty of
        TermVarTy v -> checkNameTotalityIO opts ctx (idName v)
        TermAppTy f arg -> do
            r1 <- checkNameTotalityIO opts ctx (idName f)
            case r1 of
                Left err -> pure (Left err)
                Right () -> walk arg
        TyConApp tc args -> do
            rHead <-
                if isPromotedTermFamily tc
                    then checkPromotedTcTotalityIO opts ctx tc
                    else pure (Right ())
            case rHead of
                Left err -> pure (Left err)
                Right () -> walkMany args
        AppTy f a -> walkMany [f, a]
        FunTy _ ma mult a r -> walkMany [ma, mult, a, r]
        ForAllTy ma b r -> walkMany [ma, varType (binderVar b), r]
        DepFunTy _ b r -> walkMany [varType b, r]
        DepDictTy b r -> walkMany [varType b, r]
        ExistsTy _ tv r -> walkMany [tyVarKind tv, r]
        ClassAppTy sel is d x k -> do
            r1 <- checkNameTotalityIO opts ctx (idName sel)
            case r1 of
                Left err -> pure (Left err)
                Right () -> walkMany (is ++ [d, x, k])
        CastTy t _ -> walk t
        _ -> pure (Right ())

    walkMany [] = pure (Right ())
    walkMany (t : ts) = do
        r <- walk t
        case r of
            Left err -> pure (Left err)
            Right () -> walkMany ts

checkPromotedTcTotalityIO :: OttPluginOpts -> TypeEvalCtx -> TyCon -> IO (Either String ())
checkPromotedTcTotalityIO opts ctx tc = do
    let rawOcc = getOccString (tyConName tc)
        hscEnv = tec_hsc_env ctx
    mbModOcc <- case parseUImpName rawOcc of
        Just (unitStr, modStr, varOcc) ->
            pure (Just (mkModule (stringToUnit unitStr) (mkModuleName modStr), varOcc))
        Nothing ->
            pure (fmap (\m -> (m, cleanPromotedOcc rawOcc)) (nameModule_maybe (tyConName tc)))
    case mbModOcc of
        Nothing -> pure (Right ())
        Just (modl, varOcc) -> do
            names <- readMVar (nsNames (hsc_NC hscEnv))
            case lookupOrigNameCache names modl (mkVarOcc varOcc) of
                Just nm -> checkNameTotalityIO opts ctx nm
                Nothing -> pure (Right ())

checkNameTotalityIO :: OttPluginOpts -> TypeEvalCtx -> Name -> IO (Either String ())
checkNameTotalityIO opts ctx nm = do
    mbTot <- tec_lookup_totality ctx nm
    pure $ case mbTot of
        Nothing -> Right ()
        Just tot -> checkTotalityInfo opts nm tot

checkTypesTotalityTc :: OttPluginOpts -> [Type] -> TcPluginM (Either String ())
checkTypesTotalityTc _ [] = pure (Right ())
checkTypesTotalityTc opts (t : ts) = do
    r <- checkTypeTotalityTc opts t
    case r of
        Left err -> pure (Left err)
        Right () -> checkTypesTotalityTc opts ts

checkTypeTotalityTc :: OttPluginOpts -> Type -> TcPluginM (Either String ())
checkTypeTotalityTc opts ty0 = unsafeTcPluginTcM $ do
    tcg <- getGblEnv
    walk tcg ty0
  where
    walk :: TcGblEnv -> Type -> TcM (Either String ())
    walk tcg ty = case coreFullView ty of
        TermVarTy v -> pure (checkTotalityInfo opts (idName v) (totalityInfo (idInfo v)))
        TermAppTy f arg ->
            case checkTotalityInfo opts (idName f) (totalityInfo (idInfo f)) of
                Left err -> pure (Left err)
                Right () -> walk tcg arg
        TyConApp tc args -> do
            rHead <-
                if isPromotedTermFamily tc
                    then do
                        mbFn <- resolvePromotedFunId tcg tc
                        pure $ case mbFn of
                            Just fnId -> checkTotalityInfo opts (idName fnId) (totalityInfo (idInfo fnId))
                            Nothing -> Right ()
                    else pure (Right ())
            case rHead of
                Left err -> pure (Left err)
                Right () -> walkMany tcg args
        AppTy f a -> walkMany tcg [f, a]
        FunTy _ ma mult a r -> walkMany tcg [ma, mult, a, r]
        ForAllTy ma b r -> walkMany tcg [ma, varType (binderVar b), r]
        DepFunTy _ b r -> walkMany tcg [varType b, r]
        DepDictTy b r -> walkMany tcg [varType b, r]
        ExistsTy _ tv r -> walkMany tcg [tyVarKind tv, r]
        ClassAppTy sel is d x k ->
            case checkTotalityInfo opts (idName sel) (totalityInfo (idInfo sel)) of
                Left err -> pure (Left err)
                Right () -> walkMany tcg (is ++ [d, x, k])
        CastTy t _ -> walk tcg t
        _ -> pure (Right ())

    walkMany _ [] = pure (Right ())
    walkMany tcg (t : ts) = do
        r <- walk tcg t
        case r of
            Left err -> pure (Left err)
            Right () -> walkMany tcg ts

checkTotalityInfo :: OttPluginOpts -> Name -> TotalityInfo -> Either String ()
checkTotalityInfo opts nm = \case
    TotalityFun (VerdictTotal _) -> Right ()
    TotalityFun (VerdictNotTotal reason culprit) ->
        Left
            ( showSDocUnsafe
                ( ppr nm
                    <+> text "is not total:"
                    <+> ppr (VerdictNotTotal reason culprit)
                )
            )
    TotalityFun verdict@(VerdictUnknown _ _)
        | optPolicy opts == PolicyStrictTotal ->
            Left
                ( showSDocUnsafe
                    ( ppr nm
                        <+> text "has no recorded VerdictTotal under strict-total policy:"
                        <+> ppr verdict
                    )
                )
        | otherwise -> Right ()
    TotalityFun (VerdictTotalAssuming ns)
        | optAllowAssuming opts -> Right ()
        | optPolicy opts == PolicyStrictTotal ->
            Left
                ( showSDocUnsafe
                    ( ppr nm
                        <+> text "depends on TERMINATING assumptions:"
                        <+> ppr (VerdictTotalAssuming ns)
                    )
                )
        | otherwise -> Right ()
    TotalityUnchecked
        | optPolicy opts == PolicyStrictTotal
        , isExternalName nm ->
            Left
                ( showSDocUnsafe
                    ( ppr nm
                        <+> text "has no recorded VerdictTotal under strict-total policy"
                    )
                )
        | otherwise -> Right ()
    _ -> Right ()

isPromotedTermFamily :: TyCon -> Bool
isPromotedTermFamily tc =
    let s = getOccString (tyConName tc)
     in "T:" `isPrefixOf` s || "U:" `isPrefixOf` s

cleanPromotedOcc :: String -> String
cleanPromotedOcc s
    | "U:@" `isPrefixOf` s = reverse (takeWhile (/= ':') (reverse s))
    | "U:" `isPrefixOf` s = drop 2 s
    | "T:" `isPrefixOf` s = drop 2 s
    | otherwise = s

parseUImpName :: String -> Maybe (String, String, String)
parseUImpName s
    | Just rest1 <- stripPref "U:@" s
    , (unitStr, ':' : rest2) <- break (== ':') rest1
    , (modStr, ':' : varOcc) <- break (== ':') rest2
    , not (null unitStr)
    , not (null modStr)
    , not (null varOcc) =
        Just (unitStr, modStr, varOcc)
    | otherwise = Nothing
  where
    stripPref p str
        | p `isPrefixOf` str = Just (drop (length p) str)
        | otherwise = Nothing

resolvePromotedFunId :: TcGblEnv -> TyCon -> TcM (Maybe Id)
resolvePromotedFunId tcg tc = do
    let rawOcc = getOccString (tyConName tc)
    case parseUImpName rawOcc of
        Just (unitStr, modStr, varOcc) ->
            lookupModuleFunId (mkModule (stringToUnit unitStr) (mkModuleName modStr)) varOcc
        Nothing -> do
            let varOcc = cleanPromotedOcc rawOcc
            case nameModule_maybe (tyConName tc) of
                Just defMod
                    | defMod /= tcg_mod tcg -> do
                        mbExt <- lookupModuleFunId defMod varOcc
                        case mbExt of
                            Just hit -> pure (Just hit)
                            Nothing -> lookupInRdrEnv tcg varOcc
                _ -> lookupInRdrEnv tcg varOcc

lookupModuleFunId :: Module -> String -> TcM (Maybe Id)
lookupModuleFunId mod0 occ = do
    nm <- lookupOrig mod0 (mkVarOcc occ)
    mbLocal <- tcLookupIdMaybe nm
    case mbLocal of
        Just i -> pure (Just i)
        Nothing -> do
            mbGlobal <- tryTcDiscardingErrs (pure Nothing) (Just <$> tcLookupGlobal nm)
            pure $ case mbGlobal of
                Just (AnId i) -> Just i
                _ -> Nothing

lookupInRdrEnv :: TcGblEnv -> String -> TcM (Maybe Id)
lookupInRdrEnv tcg occ =
    case lookupGRE (tcg_rdr_env tcg) (LookupRdrName (mkVarUnqual (fsLit occ)) SameNameSpace) of
        gre : _ -> do
            mbGlobal <- tryTcDiscardingErrs (pure Nothing) (Just <$> tcLookupGlobal (greName gre))
            pure $ case mbGlobal of
                Just (AnId i) -> Just i
                _ -> Nothing
        [] -> pure Nothing

traceIO :: OttPluginOpts -> String -> IO ()
traceIO opts msg =
    when (optTrace opts) $
        hPutStrLn stderr ("[OTT] " ++ msg)

traceTcMsg :: PluginState -> String -> TcPluginM ()
traceTcMsg st msg =
    tcPluginIO (traceIO (psOpts st) msg)
