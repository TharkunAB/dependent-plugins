{-# LANGUAGE LambdaCase #-}

{- |
Module      : Dependent.Plugin.Liquid
Description : GHC TcPlugin and LiquidHaskellBoot bridge for Dependent Haskell
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

GHC compiler and typechecker plugin that connects Liquid Haskell
(@liquidhaskell-boot@ and @liquid-fixpoint@) to Dependent Haskell
(@-XDependentTypes@).
-}
module Dependent.Plugin.Liquid (
    plugin,
    SolverPolicy (..),
    LiquidPluginOpts (..),
    parseLiquidPluginOpts,
) where

import Control.Monad (foldM, forM)
import Data.Char (isAlphaNum, isSpace)
import Data.Coerce (coerce)
import Data.HashMap.Strict qualified as HM
import Data.HashSet qualified as HS
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef, writeIORef)
import Data.List (intercalate, isPrefixOf, nub)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, fromMaybe, mapMaybe)
import Data.Set qualified as Set
import Numeric.Natural (Natural)
import System.IO.Unsafe (unsafePerformIO)
import Text.PrettyPrint.HughesPJ qualified as PJ
import Text.Read (readMaybe)

import Dependent.Liquid.Internal (
    LiquidConfig (..),
    defaultLiquidConfig,
 )

import Language.Fixpoint.Types (val)
import Language.Fixpoint.Types.Names (symbolString)
import Language.Fixpoint.Types.Spans (SourcePos, dummyPos, safeSourcePos)
import Language.Haskell.Liquid.GHC.Logging qualified as LHLog
import Language.Haskell.Liquid.GHC.Misc qualified as LHMisc
import Language.Haskell.Liquid.GHC.Plugin (SpecComment (..))
import Language.Haskell.Liquid.GHC.Plugin qualified as LHPlugin
import Language.Haskell.Liquid.Parse qualified as LHParse
import Language.Haskell.Liquid.Types.Names (
    LHName,
    LHResolvedName (..),
    LogicName (..),
    getLHNameResolved,
    getLHNameSymbol,
 )
import Language.Haskell.Liquid.Types.Specs (
    LiftedSpec (..),
    Spec (..),
    TargetSpec,
 )
import Language.Haskell.Liquid.Types.Types (msName)
import Language.Haskell.Liquid.UX.Config qualified as LHConfig
import Liquid.GHC.API qualified as LHAPI

import GHC.Core.Class (Class, classTyCon)
import GHC.Core.Predicate (
    EqRel (NomEq),
    Pred (ClassPred, EqPred),
    classifyPredType,
 )
import GHC.Core.TyCo.FVs (mkUnivCoDeps, tyCoVarsOfTypeList)
import GHC.Core.TyCo.Rep (
    TyLit (NumTyLit, StrTyLit),
    Type (..),
    UnivCoProvenance (..),
 )
import GHC.Data.Pair (Pair (..))
import GHC.Data.Strict qualified as Strict
import GHC.Iface.Env (lookupOrig)
import GHC.Plugins hiding (TcPlugin, (<>))
import GHC.Tc.Plugin (findImportedModule, tcPluginIO)
import GHC.Tc.Types (
    TcGblEnv (..),
    TcM,
    TcPlugin (..),
    TcPluginM,
    TcPluginSolveResult (..),
    unsafeTcPluginTcM,
 )
import GHC.Tc.Types.Constraint (
    Ct,
    ctEvCoercion,
    ctEvidence,
    ctLoc,
    ctPred,
    insolubleCt,
 )
import GHC.Tc.Types.CtLoc (ctLocOrigin, ctLocSpan)
import GHC.Tc.Types.Evidence (
    EvBindsVar,
    EvTerm (EvExpr),
    evCoercion,
 )
import GHC.Tc.Types.Origin (CtOrigin (ExprHoleOrigin))
import GHC.Tc.Utils.Env (
    tcLookupClass,
    tcLookupDataCon,
    tcLookupGlobal,
    tcLookupIdMaybe,
    tcLookupTyCon,
 )
import GHC.Tc.Utils.Monad (
    getGblEnv,
    getTopEnv,
    newUnique,
    traceTc,
    tryTcDiscardingErrs,
 )
import GHC.Tc.Utils.TcType (isMetaTyVar, tcEqType)
import GHC.Types.InlinePragma (isNoInlinePragma, neverInlinePragma)
import GHC.Types.Tickish (GenTickish (SourceNote))
import GHC.Types.TyThing (TyThing (AnId))
import GHC.Types.TypeEnv (extendTypeEnvWithIds)
import GHC.Unit.Finder qualified as Finder
import GHC.Unit.Module.Deps (imp_mods)

{- Note [Two-phase staging between TcPlugin and LiquidHaskellBoot]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Dependent Haskell needs nominal equalities (@lhs :~: rhs@ and @[W] lhs ~# rhs@)
discharged *during* typechecking so GHC can typecheck dependent pattern matches
and 'castLiquid' / 'usingLiquid' calls. Liquid Haskell (@LiquidHaskellBoot@),
by contrast, runs in 'typeCheckResultAction' *after* the entire module is
typechecked and desugared to unoptimised GHC Core.

To compose both phases soundly without reimplementing Liquid Haskell:

1. During 'tcPluginSolve':
   * Explicit bridge constraints ('LiquidEq', 'LiquidProof', 'LiquidAssume')
     and, under 'PolicyAuto', eligible ground Wanted nominal equalities emit
     System FC evidence backed by @UnivCo (PluginProv "dependent-liquid-haskell")@
     with complete 'UnivCoDeps' from the active Given coercions.
   * Each discharged goal appends a 'PendingLiquidObligation' to a per-'Module'
     registry, recording its 'SrcSpan', quantified type/term variables, active
     Given equalities, optional 'Proof' expression, and target equation.
   * Speculative hole-fit probes ('ExprHoleOrigin') are ignored so 'discardErrs'
     cannot leave stale obligations or suggest unverified hole fits.

2. During 'typeCheckResultAction' ('LHPlugin.pluginWithHook'):
   * Before 'LiquidHaskellBoot' parses specifications and invokes
     @liquid-fixpoint@, 'augmentWithBridgeObligations' pops all recorded
     'PendingLiquidObligation's for the module.
   * Each obligation becomes a synthetic top-level Core binding
     @__lh_dep_obl_k@ (injected only into Liquid Haskell's verification
     'ModGuts', never into the code-generated 'TcGblEnv') paired with a
     Liquid Haskell @ple@ pragma and refinement signature at the call site's
     'SrcSpan':
       @__lh_dep_obl_k :: x1:t1 -> ... -> _u:{() | givens} -> {_v:() | lhs == rhs}@
   * When an obligation comes from 'byLiquid' or 'liquidAssume', the Core body
     of @__lh_dep_obl_k@ evaluates the translated 'Proof' term so Liquid Haskell
     verifies every lemma precondition and brings the lemma postcondition into
     the refinement environment.
   * Unannotated pure functions referenced in bridged equalities receive
     automatic @reflect@ directives (or uninterpreted @measure@ declarations
     when marked @NOINLINE@).
   * If @liquid-fixpoint@ + Z3 reports @Unsafe@ or @Crash@ on any user
     annotation or synthetic bridge obligation, or if 'byLiquid' references an
     unverified @assume@ specification without 'liquidAssume', compilation
     fails in 'TcM' before code generation. An unproved 'UnivCo' never reaches
     compiled code.
-}

{- | Policy controlling whether bare Wanted nominal equalities (@[W] lhs ~# rhs@)
are left to explicit combinators ('PolicyExplicit') or also discharged
automatically when verified by Liquid Haskell ('PolicyAuto').
-}
data SolverPolicy
    = PolicyExplicit
    | PolicyAuto
    deriving (Eq, Ord, Show, Read)

-- | Parsed command-line options for @-fplugin-opt=Dependent.Plugin.Liquid:...@.
data LiquidPluginOpts = LiquidPluginOpts
    { lpoConfig :: !LiquidConfig
    -- ^ Default PLE fuel and per-query Z3 timeout in milliseconds.
    , lpoPolicy :: !SolverPolicy
    -- ^ Whether bare nominal equalities are discharged automatically.
    , lpoAllowAssume :: !Bool
    -- ^ Whether 'byLiquid' permits @{\-\@ assume ... \@-\}@ specs globally.
    , lpoRawLhOpts :: ![String]
    -- ^ Additional @--...@ flags forwarded directly to @LiquidHaskellBoot@.
    }
    deriving (Eq, Show)

defaultPluginOpts :: LiquidPluginOpts
defaultPluginOpts =
    LiquidPluginOpts
        { lpoConfig = defaultLiquidConfig
        , lpoPolicy = PolicyExplicit
        , lpoAllowAssume = False
        , lpoRawLhOpts = []
        }

{- | Parse @-fplugin-opt=Dependent.Plugin.Liquid:...@ options.
Options starting with @"-"@ are forwarded to @LiquidHaskellBoot@.
-}
parseLiquidPluginOpts :: [CommandLineOption] -> Either String LiquidPluginOpts
parseLiquidPluginOpts rawOpts = do
    st <- foldM applyOpt defaultPluginOpts (concatMap splitCommas rawOpts)
    Right st{lpoRawLhOpts = reverse (lpoRawLhOpts st)}
  where
    splitCommas s =
        case break (== ',') s of
            (chunk, []) -> [trim chunk | not (all isSpace chunk)]
            (chunk, _ : rest) -> [trim chunk | not (all isSpace chunk)] ++ splitCommas rest

    trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace

    readNatOpt key v =
        case readMaybe v :: Maybe Natural of
            Just n -> Right n
            Nothing -> Left ("Dependent.Plugin.Liquid: invalid natural for '" ++ key ++ "': " ++ v)

    applyOpt st opt
        | opt == "explicit" || opt == "policy=explicit" =
            Right st{lpoPolicy = PolicyExplicit}
        | opt == "auto" || opt == "policy=auto" =
            Right st{lpoPolicy = PolicyAuto}
        | opt == "allow-assume" =
            Right st{lpoAllowAssume = True}
        | Just v <- stripKey "ple-fuel=" opt = do
            n <- readNatOpt "ple-fuel" v
            Right st{lpoConfig = (lpoConfig st){lcPleFuel = n}}
        | Just v <- stripKey "timeout-ms=" opt = do
            n <- readNatOpt "timeout-ms" v
            Right st{lpoConfig = (lpoConfig st){lcTimeoutMs = max 50 n}}
        | "-" `isPrefixOf` opt =
            Right st{lpoRawLhOpts = opt : lpoRawLhOpts st}
        | otherwise =
            Left ("Dependent.Plugin.Liquid: unrecognized option '" ++ opt ++ "'")

    stripKey prefix s
        | prefix `isPrefixOf` s = Just (drop (length prefix) s)
        | otherwise = Nothing

{- | GHC plugin entry point for @-fplugin=Dependent.Plugin.Liquid@.
See Note [Two-phase staging between TcPlugin and LiquidHaskellBoot].
-}
plugin :: Plugin
plugin =
    lhBase
        { driverPlugin = configureDynFlags
        , tcPlugin = \rawOpts ->
            Just
                TcPlugin
                    { tcPluginInit = initTcState rawOpts
                    , tcPluginSolve = solveLiquidGoals
                    , tcPluginRewrite = \_ -> emptyUFM
                    , tcPluginPostTc = \_ -> pure ()
                    , tcPluginShutdown = \_ -> pure ()
                    }
        , pluginRecompile = flagRecompile
        }
  where
    lhBase = LHPlugin.pluginWithHook bridgeCheckHook

    configureDynFlags opts hscEnv0 = do
        hscEnv1 <- driverPlugin lhBase opts hscEnv0
        pure
            hscEnv1
                { hsc_dflags =
                    hsc_dflags hscEnv1
                        `gopt_set` Opt_ExposeAllUnfoldings
                }

bridgeCheckHook :: LHPlugin.LiquidCheckHook
bridgeCheckHook =
    LHPlugin.LiquidCheckHook
        { LHPlugin.lchPrepareConfig = prepareBridgeConfig
        , LHPlugin.lchAugmentModule = augmentWithBridgeObligations
        , LHPlugin.lchInspectSpec = inspectBridgeAudit
        }

prepareBridgeConfig ::
    [CommandLineOption] ->
    ([CommandLineOption], LHConfig.Config -> Either (SrcSpan, PJ.Doc) LHConfig.Config)
prepareBridgeConfig rawOpts =
    case parseLiquidPluginOpts rawOpts of
        Left err -> ([], \_ -> Left (noSrcSpan, PJ.text err))
        Right opts -> (lpoRawLhOpts opts, Right . applyBridgeDefaults opts)
  where
    applyBridgeDefaults opts cfg =
        let lc = lpoConfig opts
            defFuel = fromInteger (toInteger (lcPleFuel lc))
            defTmo = fromInteger (toInteger (lcTimeoutMs lc))
         in cfg
                { LHConfig.adtSpec = True
                , LHConfig.reflection = True
                , LHConfig.higherorder = True
                , LHConfig.proofLogicEvalLocal = True
                , LHConfig.pleWithUndecidedGuards = True
                , LHConfig.etabeta = True
                , LHConfig.dependantCase = True
                , LHConfig.pruneUnsorted = True
                , LHConfig.noCheckUnknown = True
                , LHConfig.fuel =
                    case LHConfig.fuel cfg of
                        Just f -> Just f
                        Nothing -> Just defFuel
                , LHConfig.smtTimeout =
                    case LHConfig.smtTimeout cfg of
                        Just t -> Just t
                        Nothing -> Just defTmo
                }

-- ---------------------------------------------------------------------------
-- Per-Module Pending Obligation & Audit State
-- ---------------------------------------------------------------------------

data PendingLiquidObligation = PendingLiquidObligation
    { ploKey :: !String
    , ploSpan :: !SrcSpan
    , ploConfig :: !LiquidConfig
    , ploKind :: !Kind
    , ploLhs :: !Type
    , ploRhs :: !Type
    , ploGivens :: ![(Type, Type)]
    , ploProof :: !(Maybe (Bool, Type))
    }

pendingObligationsRef :: IORef (Map.Map Module [PendingLiquidObligation])
pendingObligationsRef = unsafePerformIO (newIORef Map.empty)
{-# NOINLINE pendingObligationsRef #-}

moduleAuditFailedRef :: IORef (Set.Set Module)
moduleAuditFailedRef = unsafePerformIO (newIORef Set.empty)
{-# NOINLINE moduleAuditFailedRef #-}

recordPendingObligation :: Module -> PendingLiquidObligation -> IO ()
recordPendingObligation mod0 obl =
    atomicModifyIORef' pendingObligationsRef $ \m ->
        let cur = Map.findWithDefault [] mod0 m
            exists = any (\o -> ploSpan o == ploSpan obl && ploKey o == ploKey obl) cur
            next = if exists then cur else cur ++ [obl]
         in (Map.insert mod0 next m, ())

popPendingObligations :: Module -> IO [PendingLiquidObligation]
popPendingObligations mod0 =
    atomicModifyIORef' pendingObligationsRef $ \m ->
        (Map.delete mod0 m, Map.findWithDefault [] mod0 m)

markAuditFailed :: Module -> IO ()
markAuditFailed mod0 =
    atomicModifyIORef' moduleAuditFailedRef (\s -> (Set.insert mod0 s, ()))

consumeAuditStatus :: Module -> IO Bool
consumeAuditStatus mod0 =
    atomicModifyIORef' moduleAuditFailedRef $ \s ->
        (Set.delete mod0 s, not (mod0 `Set.member` s))

-- ---------------------------------------------------------------------------
-- Phase 1: Typechecker Plugin (Discharging Constraints & Recording Obligations)
-- ---------------------------------------------------------------------------

data TcState = TcState
    { tsOpts :: !LiquidPluginOpts
    , tsOptErr :: !(Maybe String)
    , tsCachedClasses :: !(IORef (Maybe CachedLiquidClasses))
    }

data CachedLiquidClasses = CachedLiquidClasses
    { clcLiquidEqCls :: !Class
    , clcLiquidProofCls :: !Class
    , clcLiquidAssumeCls :: !Class
    , clcTyEqTc :: !TyCon
    , clcReflDc :: !DataCon
    }

initTcState :: [CommandLineOption] -> TcPluginM TcState
initTcState rawOpts = do
    let (opts, optErr) =
            case parseLiquidPluginOpts rawOpts of
                Right o -> (o, Nothing)
                Left e -> (defaultPluginOpts, Just e)
    clsRef <- tcPluginIO (newIORef Nothing)
    pure
        TcState
            { tsOpts = opts
            , tsOptErr = optErr
            , tsCachedClasses = clsRef
            }

getCachedClasses :: TcState -> TcPluginM (Maybe CachedLiquidClasses)
getCachedClasses st = do
    mb <- tcPluginIO (readIORef (tsCachedClasses st))
    case mb of
        Just hit -> pure (Just hit)
        Nothing -> do
            liqFind <- findImportedModule (mkModuleName "Dependent.Liquid") NoPkgQual
            case liqFind of
                Finder.Found _ liqMod -> do
                    let eqMod = mkModule (stringToUnit "ghc-internal") (mkModuleName "GHC.Internal.Data.Type.Equality")
                    classes <- unsafeTcPluginTcM $ do
                        eqCls <- lookupOrig liqMod (mkTcOcc "LiquidEq") >>= tcLookupClass
                        prfCls <- lookupOrig liqMod (mkTcOcc "LiquidProof") >>= tcLookupClass
                        asmCls <- lookupOrig liqMod (mkTcOcc "LiquidAssume") >>= tcLookupClass
                        tyEqTc <- lookupOrig eqMod (mkTcOcc ":~:") >>= tcLookupTyCon
                        reflDc <- lookupOrig eqMod (mkDataOcc "Refl") >>= tcLookupDataCon
                        pure
                            CachedLiquidClasses
                                { clcLiquidEqCls = eqCls
                                , clcLiquidProofCls = prfCls
                                , clcLiquidAssumeCls = asmCls
                                , clcTyEqTc = tyEqTc
                                , clcReflDc = reflDc
                                }
                    tcPluginIO (writeIORef (tsCachedClasses st) (Just classes))
                    pure (Just classes)
                _ -> pure Nothing

data GoalKind
    = GoalDirectEq !Type
    | GoalProofImport !Bool !Type !Type
    | GoalBareNominal

data LiquidCandidate = LiquidCandidate
    { lcCt :: !Ct
    , lcClass :: !(Maybe (Class, [Type]))
    , lcKind :: !Kind
    , lcLhs :: !Type
    , lcRhs :: !Type
    , lcFlavor :: !GoalKind
    }

isSpeculativeHoleCt :: Ct -> Bool
isSpeculativeHoleCt ct =
    case ctLocOrigin (ctLoc ct) of
        ExprHoleOrigin _ -> True
        _ -> False

classifyLiquidWanted :: SolverPolicy -> Maybe CachedLiquidClasses -> Ct -> Maybe LiquidCandidate
classifyLiquidWanted policy mbCls ct
    | isSpeculativeHoleCt ct = Nothing
    | insolubleCt ct = Nothing
    | hasCoercionHole predTy = Nothing
    | any isMetaTyVar (tyCoVarsOfTypeList predTy) = Nothing
    | otherwise =
        case classifyPredType predTy of
            ClassPred cls args
                | Just c <- mbCls
                , cls == clcLiquidEqCls c
                , [k, cfgTy, lhs, rhs] <- args ->
                    Just
                        LiquidCandidate
                            { lcCt = ct
                            , lcClass = Just (cls, args)
                            , lcKind = k
                            , lcLhs = lhs
                            , lcRhs = rhs
                            , lcFlavor = GoalDirectEq cfgTy
                            }
                | Just c <- mbCls
                , cls == clcLiquidProofCls c
                , [k, cfgTy, prfTy, lhs, rhs] <- args ->
                    Just
                        LiquidCandidate
                            { lcCt = ct
                            , lcClass = Just (cls, args)
                            , lcKind = k
                            , lcLhs = lhs
                            , lcRhs = rhs
                            , lcFlavor = GoalProofImport False cfgTy prfTy
                            }
                | Just c <- mbCls
                , cls == clcLiquidAssumeCls c
                , [k, cfgTy, prfTy, lhs, rhs] <- args ->
                    Just
                        LiquidCandidate
                            { lcCt = ct
                            , lcClass = Just (cls, args)
                            , lcKind = k
                            , lcLhs = lhs
                            , lcRhs = rhs
                            , lcFlavor = GoalProofImport True cfgTy prfTy
                            }
            EqPred NomEq lhs rhs
                | policy == PolicyAuto
                , let k = typeKind lhs
                , k `tcEqType` typeKind rhs
                , not (tcIsLiftedTypeKind k)
                , tcIsLiftedTypeKind (typeKind k)
                , not (lhs `tcEqType` rhs)
                , isSupportedAutoIndex lhs
                , isSupportedAutoIndex rhs ->
                    Just
                        LiquidCandidate
                            { lcCt = ct
                            , lcClass = Nothing
                            , lcKind = k
                            , lcLhs = lhs
                            , lcRhs = rhs
                            , lcFlavor = GoalBareNominal
                            }
            _ -> Nothing
  where
    predTy = ctPred ct

isSupportedAutoIndex :: Type -> Bool
isSupportedAutoIndex ty0 =
    case coreFullView ty0 of
        TermVarTy _ -> True
        TyVarTy tv ->
            let ki = tyVarKind tv
             in not (tcIsLiftedTypeKind ki) && tcIsLiftedTypeKind (typeKind ki)
        LitTy (NumTyLit _) -> True
        LitTy (StrTyLit _) -> True
        TermAppTy _ arg -> isSupportedAutoIndex arg
        TyConApp _ args ->
            all (\a -> tcIsLiftedTypeKind (typeKind a) || isSupportedAutoIndex a) args
        CastTy t _ -> isSupportedAutoIndex t
        _ -> False

solveLiquidGoals :: TcState -> EvBindsVar -> [Ct] -> [Ct] -> TcPluginM TcPluginSolveResult
solveLiquidGoals st _evBindsVar givens wanteds
    | null wanteds = pure (TcPluginOk [] [])
    | Just _ <- tsOptErr st = pure (TcPluginOk [] [])
    | otherwise = do
        mbCls <- getCachedClasses st
        let opts = tsOpts st
            candidates = mapMaybe (classifyLiquidWanted (lpoPolicy opts) mbCls) wanteds
        if null candidates
            then pure (TcPluginOk [] [])
            else unsafeTcPluginTcM $ do
                gblEnv <- getGblEnv
                let curMod = tcg_mod gblEnv
                    givenTriples = extractGivenEquations givens
                    givenPairs = [(l, r) | (l, r, _) <- givenTriples]
                    usedGivenCos = [co | (_, _, co) <- givenTriples]
                solved <- forM candidates $ \cand -> do
                    let ct = lcCt cand
                        sp = RealSrcSpan (ctLocSpan (ctLoc ct)) Strict.Nothing
                        effCfg = resolveGoalConfig (lpoConfig opts) (lcFlavor cand)
                        mbPrf =
                            case lcFlavor cand of
                                GoalProofImport allowAssumed _ prfTy ->
                                    Just (allowAssumed || lpoAllowAssume opts, prfTy)
                                _ -> Nothing
                        keyStr =
                            showSDocUnsafe
                                (ppr (lcLhs cand, lcRhs cand, fmap snd mbPrf, givenPairs))
                        obl =
                            PendingLiquidObligation
                                { ploKey = keyStr
                                , ploSpan = sp
                                , ploConfig = effCfg
                                , ploKind = lcKind cand
                                , ploLhs = lcLhs cand
                                , ploRhs = lcRhs cand
                                , ploGivens = givenPairs
                                , ploProof = mbPrf
                                }
                    if lcLhs cand `tcEqType` lcRhs cand && mbPrf == Nothing
                        then do
                            let co = mkNomReflCo (lcLhs cand)
                            pure (mkCandidateEv mbCls cand co, ct)
                        else do
                            liftIO (recordPendingObligation curMod obl)
                            traceTc "dependent-liquid-haskell: staged obligation" (ppr (ctPred ct))
                            let co = mkLiquidUnivCo usedGivenCos (lcLhs cand) (lcRhs cand)
                            pure (mkCandidateEv mbCls cand co, ct)
                pure (TcPluginOk solved [])

extractGivenEquations :: [Ct] -> [(Type, Type, Coercion)]
extractGivenEquations = concatMap extractOne
  where
    extractOne ct =
        let baseCo = ctEvCoercion (ctEvidence ct)
         in case classifyPredType (ctPred ct) of
                EqPred NomEq l r
                    | typeKind l `tcEqType` typeKind r
                    , not (l `tcEqType` r)
                    , not (tcIsLiftedTypeKind (typeKind l)) ->
                        [(l, r, baseCo)]
                ClassPred cls args
                    | getOccString cls `elem` ["~", "~~"]
                    , r : l : _ <- reverse args
                    , typeKind l `tcEqType` typeKind r
                    , not (l `tcEqType` r)
                    , not (tcIsLiftedTypeKind (typeKind l)) ->
                        let selCo = mkSelCo (SelTyCon (length args - 1) Nominal) baseCo
                            Pair kl kr = coercionKind selCo
                         in [(l, r, selCo) | kl `tcEqType` l && kr `tcEqType` r]
                _ -> []

resolveGoalConfig :: LiquidConfig -> GoalKind -> LiquidConfig
resolveGoalConfig baseCfg = \case
    GoalBareNominal -> baseCfg
    GoalDirectEq cfgTy -> peelLiquidConfigType baseCfg 16 cfgTy
    GoalProofImport _ cfgTy _ -> peelLiquidConfigType baseCfg 16 cfgTy

peelLiquidConfigType :: LiquidConfig -> Int -> Type -> LiquidConfig
peelLiquidConfigType baseCfg 0 _ = baseCfg
peelLiquidConfigType baseCfg fuel ty0 =
    case splitTyConApp_maybe (coreFullView ty0) of
        Just (tc, args)
            | Just dc <- isPromotedDataCon_maybe tc
            , getOccString (dataConName dc) == "LiquidConfig"
            , [fTy, tTy] <- args
            , Just f <- isNumLitTy (coreFullView fTy)
            , Just t <- isNumLitTy (coreFullView tTy) ->
                LiquidConfig
                    { lcPleFuel = fromInteger (max 0 f)
                    , lcTimeoutMs = fromInteger (max 50 t)
                    }
            | otherwise ->
                let occ = cleanPromotedOcc (getOccString (tyConName tc))
                 in case (occ, args) of
                        ("DefaultLiquidConfig", []) -> baseCfg
                        ("defaultLiquidConfig", []) -> baseCfg
                        ("setPleFuel", [nTy, inner])
                            | Just n <- isNumLitTy (coreFullView nTy) ->
                                let innerCfg = peelLiquidConfigType baseCfg (fuel - 1) inner
                                 in innerCfg{lcPleFuel = fromInteger (max 0 n)}
                        ("setTimeoutMs", [nTy, inner])
                            | Just n <- isNumLitTy (coreFullView nTy) ->
                                let innerCfg = peelLiquidConfigType baseCfg (fuel - 1) inner
                                 in innerCfg{lcTimeoutMs = fromInteger (max 50 n)}
                        _ -> baseCfg
        _ -> baseCfg

cleanPromotedOcc :: String -> String
cleanPromotedOcc s
    | "U:@" `isPrefixOf` s = reverse (takeWhile (/= ':') (reverse s))
    | "U:" `isPrefixOf` s = drop 2 s
    | "T:" `isPrefixOf` s = drop 2 s
    | otherwise = s

mkLiquidUnivCo :: [Coercion] -> Type -> Type -> Coercion
mkLiquidUnivCo usedGivenCos lhs rhs =
    mkUnivCoAddTypeDeps
        (PluginProv "dependent-liquid-haskell")
        (mkUnivCoDeps usedGivenCos)
        Nominal
        lhs
        rhs

mkCandidateEv :: Maybe CachedLiquidClasses -> LiquidCandidate -> Coercion -> EvTerm
mkCandidateEv mbCls cand co =
    case (lcClass cand, mbCls) of
        (Just (cls, clsArgs), Just c) ->
            let clsDc = tyConSingleDataCon (classTyCon cls)
                reflBase = mkCoreApps (Var (dataConWrapId (clcReflDc c))) [Type (lcKind cand), Type (lcLhs cand)]
                tyEqCo =
                    mkSubCo
                        ( mkTyConAppCo
                            Nominal
                            (clcTyEqTc c)
                            [mkNomReflCo (lcKind cand), mkNomReflCo (lcLhs cand), co]
                        )
                methodExpr = mkCast reflBase tyEqCo
             in EvExpr (mkCoreApps (Var (dataConWrapId clsDc)) (map Type clsArgs ++ [methodExpr]))
        _ ->
            evCoercion co

-- ---------------------------------------------------------------------------
-- Phase 2: Synthesizing CoreBinds & SpecComments for LiquidHaskellBoot
-- ---------------------------------------------------------------------------

data SpecAuditEnv = SpecAuditEnv
    { saeKnownLogicNames :: !(Set.Set Name)
    , saeKnownLogicModOccs :: !(Set.Set (ModuleName, String))
    , saeKnownLogicOccs :: !(Set.Set String)
    , saeVerifiedSpecs :: !(Set.Set Name)
    , saeVerifiedOccs :: !(Set.Set String)
    , saeAssumedSpecs :: !(Set.Set Name)
    , saeAssumedOccs :: !(Set.Set String)
    , saeLocalBindIds :: !(Map.Map Name Id)
    }

buildSpecAuditEnv ::
    LHConfig.Config ->
    TcGblEnv ->
    ModGuts ->
    [SpecComment] ->
    TcM SpecAuditEnv
buildSpecAuditEnv cfg tcg guts specComments = do
    hscEnv <- getTopEnv
    let impMods = Map.keys (imp_mods (tcg_imports tcg))
    loadedDeps <- LHPlugin.findRelevantSpecs cfg hscEnv impMods
    let userBareSpec =
            case LHParse.parseSpecComments (coerce specComments) of
                Left _ -> snd (LHParse.hsSpecificationP (moduleName (tcg_mod tcg)) [])
                Right bps -> snd (LHParse.hsSpecificationP (moduleName (tcg_mod tcg)) bps)

        locSymOcc ls = symbolString (val ls)
        lhNameOcc lhn = symbolString (getLHNameSymbol (val lhn))

        localReflOccs =
            Set.fromList $
                map lhNameOcc (HS.toList (reflects userBareSpec))
                    ++ map lhNameOcc (HS.toList (inlines userBareSpec))
                    ++ map lhNameOcc (HS.toList (hmeas userBareSpec))
                    ++ map (lhNameOcc . msName) (measures userBareSpec)
                    ++ map (lhNameOcc . msName) (omeasures userBareSpec)
                    ++ map locSymOcc (HS.toList (privateReflects userBareSpec))

        localAsmOccs = Set.fromList [lhNameOcc lhn | (lhn, _) <- asmSigs userBareSpec]
        localSigOccs =
            Set.fromList [lhNameOcc lhn | (lhn, _) <- sigs userBareSpec]
                `Set.union` localReflOccs

        extractGhcNames :: (Foldable f) => (a -> LHName) -> f a -> [Name]
        extractGhcNames proj xs =
            [ nm
            | x <- foldr (:) [] xs
            , Just nm <- [lhResolvedGhcName (proj x)]
            ]

        nonAssumptionLoaded =
            [ lspec
            | LHPlugin.LoadedSpec _ _ lspec <- HM.elems loadedDeps
            ]

        impLogicNames =
            Set.fromList $
                concat
                    [ extractGhcNames (val . msName) (HM.elems (liftedMeasures lspec))
                        ++ extractGhcNames (val . msName) (HS.toList (liftedOmeasures lspec))
                        ++ [ nm
                           | (ln, _) <- HS.toList (liftedExpSigs lspec)
                           , Just nm <- [lhResolvedGhcName ln]
                           ]
                    | lspec <- nonAssumptionLoaded
                    ]

        impLogicModOccs =
            Set.fromList
                [ (modNm, stripModQual symStr)
                | (sm, LHPlugin.LoadedSpec _ _ lspec) <- HM.toList loadedDeps
                , let modNm = moduleName (LHAPI.unStableModule sm)
                , symStr <-
                    map symbolString (HM.keys (liftedMeasures lspec))
                        ++ map (lhNameOcc . msName) (HS.toList (liftedOmeasures lspec))
                        ++ [symbolString (getLHNameSymbol ln) | (ln, _) <- HS.toList (liftedExpSigs lspec)]
                ]

        impVerifiedNames =
            Set.fromList
                ( concat
                    [ extractGhcNames (val . fst) (HS.toList (liftedSigs lspec))
                    | lspec <- nonAssumptionLoaded
                    ]
                )
                `Set.union` impLogicNames

        impAssumedNames =
            Set.fromList
                [ nm
                | (sm, LHPlugin.LoadedSpec _ _ lspec) <- HM.toList loadedDeps
                , let modNmStr = moduleNameString (moduleName (LHAPI.unStableModule sm))
                , not ("_LHAssumptions" `isSuffixOfStr` modNmStr)
                , nm <- extractGhcNames (val . fst) (HS.toList (liftedAsmSigs lspec))
                ]

        localIds =
            Map.fromList
                [ (idName b, b)
                | b <- bindersOfBinds (mg_binds guts)
                ]

    pure
        SpecAuditEnv
            { saeKnownLogicNames = impLogicNames
            , saeKnownLogicModOccs = impLogicModOccs
            , saeKnownLogicOccs = localReflOccs
            , saeVerifiedSpecs = impVerifiedNames
            , saeVerifiedOccs = localSigOccs
            , saeAssumedSpecs = impAssumedNames
            , saeAssumedOccs = localAsmOccs
            , saeLocalBindIds = localIds
            }
  where
    isSuffixOfStr suf s = drop (length s - length suf) s == suf
    stripModQual s = reverse (takeWhile (/= '.') (reverse s))

lhResolvedGhcName :: LHName -> Maybe Name
lhResolvedGhcName lhn =
    case getLHNameResolved lhn of
        LHRGHC nm -> Just nm
        LHRLogic (LogicName _ _ mbNm) -> mbNm
        _ -> Nothing

augmentWithBridgeObligations ::
    LHConfig.Config ->
    ModSummary ->
    TcGblEnv ->
    ModGuts ->
    [SpecComment] ->
    TcM (TcGblEnv, ModGuts, [SpecComment])
augmentWithBridgeObligations cfg ms tcg guts0 specComments0 = do
    let thisMod = ms_mod ms
    obls <- liftIO (popPendingObligations thisMod)
    auditEnv <- buildSpecAuditEnv cfg tcg guts0 specComments0
    if null obls
        then do
            let lazyComments = buildAutoLazyComments tcg auditEnv Map.empty (mg_binds guts0)
            pure (tcg, guts0, specComments0 ++ lazyComments)
        else do
            usedLogicFunsRef <- liftIO (newIORef (Map.empty :: Map.Map Name Id))
            usedTypeNatSubRef <- liftIO (newIORef False)

            mbTypeNatSubId <- mkTypeNatSubHelper thisMod

            synthResults <- forM (zip [0 :: Int ..] obls) $ \(idx, obl) ->
                synthesizeOneObligation
                    ms
                    tcg
                    auditEnv
                    mbTypeNatSubId
                    usedLogicFunsRef
                    usedTypeNatSubRef
                    idx
                    obl

            let (oblBinds, oblComments) = unzip (catMaybes synthResults)
            usedFuns <- liftIO (readIORef usedLogicFunsRef)
            usedTnSub <- liftIO (readIORef usedTypeNatSubRef)

            autoReflectComments <- buildAutoReflectComments tcg auditEnv (Map.elems usedFuns)
            let lazyComments = buildAutoLazyComments tcg auditEnv usedFuns (mg_binds guts0)

            let (tnSubBinds, tnSubComments) =
                    if usedTnSub
                        then buildTypeNatSubArtifacts mbTypeNatSubId
                        else ([], [])
                allExtraBinds = tnSubBinds ++ oblBinds
                extraIds = bindersOfBinds allExtraBinds
                rdrEnv1 =
                    foldl'
                        extendGlobalRdrEnv
                        (tcg_rdr_env tcg)
                        [mkLocalVanillaGRE NoParent (idName i) | i <- extraIds]
                typeEnv1 = extendTypeEnvWithIds (tcg_type_env tcg) extraIds
                tcg1 = tcg{tcg_rdr_env = rdrEnv1, tcg_type_env = typeEnv1}
                allComments = specComments0 ++ lazyComments ++ tnSubComments ++ autoReflectComments ++ concat oblComments
                guts1 = guts0{mg_binds = mg_binds guts0 ++ allExtraBinds}

            pure (tcg1, guts1, allComments)

inspectBridgeAudit :: LHConfig.Config -> ModSummary -> TcGblEnv -> TargetSpec -> TcM Bool
inspectBridgeAudit _cfg ms _tcg _targetSpec =
    liftIO (consumeAuditStatus (ms_mod ms))

-- ---------------------------------------------------------------------------
-- Synthesizing Individual Proof Obligations
-- ---------------------------------------------------------------------------

data ParamEntry = ParamEntry
    { peOrigVar :: !Var
    , peFreshId :: !Id
    , peName :: !String
    , peHsType :: !Type
    , peReft :: !(Maybe String)
    }

synthesizeOneObligation ::
    ModSummary ->
    TcGblEnv ->
    SpecAuditEnv ->
    Id ->
    IORef (Map.Map Name Id) ->
    IORef Bool ->
    Int ->
    PendingLiquidObligation ->
    TcM (Maybe (CoreBind, [SpecComment]))
synthesizeOneObligation ms tcg auditEnv tnSubId usedFunsRef usedTnSubRef idx obl = do
    let thisMod = ms_mod ms
        rdrEnv = tcg_rdr_env tcg
        sp = ploSpan obl
        spPos = spanToSourcePos ms sp
        allTypes =
            [ploLhs obl, ploRhs obl]
                ++ concat [[l, r] | (l, r) <- ploGivens obl]
                ++ maybe [] (\(_, pTy) -> [pTy]) (ploProof obl)
        rawVars = collectOrderedOblVars allTypes

    (tyParams, paramEntries) <- buildParamEntries rawVars
    tnSubGuardsRef <- liftIO (newIORef ([] :: [String]))
    let paramMap = Map.fromList [(peOrigVar pe, pe) | pe <- paramEntries]
        recordLogicFn fnId =
            liftIO $ atomicModifyIORef' usedFunsRef (\m -> (Map.insert (idName fnId) fnId m, ()))
        recordTnSub x y = do
            liftIO (writeIORef usedTnSubRef True)
            let g =
                    "((__lh_typenat_sub "
                        ++ x
                        ++ " "
                        ++ y
                        ++ " >= 0) && ((("
                        ++ x
                        ++ ") >= ("
                        ++ y
                        ++ ")) => (__lh_typenat_sub "
                        ++ x
                        ++ " "
                        ++ y
                        ++ " == ("
                        ++ x
                        ++ ") - ("
                        ++ y
                        ++ "))))"
            liftIO $ atomicModifyIORef' tnSubGuardsRef (\gs -> (gs ++ [g], ()))

    eLhs <- renderTypeAsLhExpr tcg auditEnv paramMap recordLogicFn recordTnSub (ploLhs obl)
    eRhs <- renderTypeAsLhExpr tcg auditEnv paramMap recordLogicFn recordTnSub (ploRhs obl)
    eGivens <- forM (ploGivens obl) $ \(gL, gR) -> do
        rL <- renderTypeAsLhExpr tcg auditEnv paramMap recordLogicFn recordTnSub gL
        rR <- renderTypeAsLhExpr tcg auditEnv paramMap recordLogicFn recordTnSub gR
        pure (liftA2 (\a b -> "(" ++ a ++ " == " ++ b ++ ")") rL rR)

    eParamSigs <- forM paramEntries $ \pe -> do
        case renderHsTypeForLh rdrEnv (peHsType pe) of
            Left err -> pure (Left err)
            Right tyStr ->
                pure $
                    Right $
                        case peReft pe of
                            Nothing -> peName pe ++ " : " ++ tyStr
                            Just rf -> "{ " ++ peName pe ++ " : " ++ tyStr ++ " | " ++ rf ++ " }"

    ePrfBody <-
        case ploProof obl of
            Nothing -> pure (Right (Var unitDataConId))
            Just (allowAssumed, prfTy) ->
                translateProofToCore tcg auditEnv sp allowAssumed paramMap prfTy

    case (eLhs, eRhs, sequence eGivens, sequence eParamSigs, ePrfBody) of
        (Right lhsStr, Right rhsStr, Right givenPreds, Right paramSigParts, Right prfCore) -> do
            tnSubGuards <- liftIO (nub <$> readIORef tnSubGuardsRef)
            uObl <- newUnique
            uUnit <- newUnique
            uKeep <- newUnique
            let oblOccStr = "__lh_dep_obl_" ++ show idx
                oblName = mkExternalName uObl thisMod (mkVarOcc oblOccStr) sp
                unitParamId = mkSysLocal (fsLit "_lh_u") uUnit ManyTy unitTy
                keepId = mkSysLocal (fsLit "_lh_keep") uKeep ManyTy intTy
                valIds = map peFreshId paramEntries ++ [unitParamId]
                monoFnTy =
                    foldr
                        (mkVisFunTy unmatchableDataConTy ManyTy)
                        unitTy
                        (map varType valIds)
                polyFnTy =
                    foldr
                        (\tv acc -> ForAllTy unmatchableDataConTy (Bndr tv Specified) acc)
                        monoFnTy
                        tyParams
                oblId0 = mkLocalVar VanillaId oblName ManyTy polyFnTy vanillaIdInfo
                oblId = setIdExported (oblId0 `setInlinePragma` neverInlinePragma)
                tickedBody = wrapSourceNote sp prfCore
                rhsCore = mkLams (tyParams ++ valIds) tickedBody

                unitArgSig =
                    case givenPreds ++ tnSubGuards of
                        [] -> "_lh_u : ()"
                        ps -> "{ _lh_u : () | " ++ intercalate " && " ps ++ " }"
                resSig = "{ _lh_v : () | (" ++ lhsStr ++ ") == (" ++ rhsStr ++ ") }"
                fullSig = intercalate " -> " (paramSigParts ++ [unitArgSig, resSig])
                pleComments =
                    [ SpecComment (spPos, "ple " ++ oblOccStr)
                    | lcPleFuel (ploConfig obl) > 0
                    ]
                sigComment = SpecComment (spPos, oblOccStr ++ " :: " ++ fullSig)

            -- Ensure tnSubId stays alive if referenced only in refinements
            let cleanRhs =
                    if "__lh_typenat_sub" `isSubstr` fullSig
                        then
                            mkLams
                                (tyParams ++ valIds)
                                ( wrapSourceNote
                                    sp
                                    ( Let
                                        (NonRec keepId (mkCoreApps (Var tnSubId) [mkIntLit0 tcg, mkIntLit0 tcg]))
                                        prfCore
                                    )
                                )
                        else rhsCore

            pure (Just (NonRec oblId cleanRhs, pleComments ++ [sigComment]))
        (e1, e2, e3, e4, e5) -> do
            let errs =
                    leftsOf e1
                        ++ leftsOf e2
                        ++ either (: []) (const []) e3
                        ++ either (: []) (const []) e4
                        ++ leftsOf e5
                errMsg = case errs of
                    m : _ -> m
                    [] -> "Unsupported type expression in Liquid proof obligation"
            LHLog.addTcRnUnknownMessages [(sp, PJ.text errMsg)]
            liftIO (markAuditFailed thisMod)
            pure Nothing
  where
    leftsOf (Left e) = [e]
    leftsOf (Right _) = []

    mkIntLit0 tcgEnv = mkIntExpr (targetPlatform (hsc_dflags_from_tcg tcgEnv)) 0
    hsc_dflags_from_tcg _ = ms_hspp_opts ms

    isSubstr needle hay = any (needle `isPrefixOf`) (tailsOf hay)
    tailsOf [] = [[]]
    tailsOf s@(_ : xs) = s : tailsOf xs

collectOrderedOblVars :: [Type] -> [Var]
collectOrderedOblVars tys = nub (concatMap walk tys)
  where
    walk ty0 =
        case coreFullView ty0 of
            TermVarTy v -> walk (varType v) ++ [v]
            TyVarTy tv -> walk (tyVarKind tv) ++ [tv]
            TermAppTy f arg -> walk (varType f) ++ walk arg
            AppTy t1 t2 -> walk t1 ++ walk t2
            TyConApp _ args -> concatMap walk args
            ForAllTy _ (Bndr tv _) body -> filter (/= tv) (walk body)
            FunTy _ _ _ a b -> walk a ++ walk b
            DepFunTy _ b body -> walk (varType b) ++ filter (/= b) (walk body)
            DepDictTy b body -> walk (varType b) ++ filter (/= b) (walk body)
            ExistsTy _ tv body -> filter (/= tv) (walk body)
            ClassAppTy _ as b c d -> concatMap walk (as ++ [b, c, d])
            CastTy t _ -> walk t
            _ -> []

buildParamEntries :: [Var] -> TcM ([TyVar], [ParamEntry])
buildParamEntries rawVars = go [] [] (0 :: Int) rawVars
  where
    go tyAcc valAcc _ [] = pure (reverse tyAcc, reverse valAcc)
    go tyAcc valAcc !ix (v : vs)
        | isTyVar v =
            let ki = tyVarKind v
             in if tcIsLiftedTypeKind ki
                    then go (v : tyAcc) valAcc ix vs
                    else
                        if ki `tcEqType` naturalTy
                            then do
                                pe <- mkEntry v ix intTy (Just (\nm -> nm ++ " >= 0"))
                                go tyAcc (pe : valAcc) (ix + 1) vs
                            else
                                if tcIsLiftedTypeKind (typeKind ki)
                                    then do
                                        pe <- mkEntry v ix ki Nothing
                                        go tyAcc (pe : valAcc) (ix + 1) vs
                                    else go tyAcc valAcc ix vs
        | otherwise = do
            let vTy = varType v
                (hsTy, mbRf)
                    | vTy `tcEqType` naturalTy = (intTy, Just (\nm -> nm ++ " >= 0"))
                    | otherwise = (vTy, Nothing)
            pe <- mkEntry v ix hsTy mbRf
            go tyAcc (pe : valAcc) (ix + 1) vs

    mkEntry origVar ix hsTy mbRfFn = do
        u <- newUnique
        let rawBase = filter (\c -> isAlphaNum c || c == '_') (getOccString origVar)
            cleanBase = if null rawBase then "x" else rawBase
            pName = "lh_" ++ cleanBase ++ "_" ++ show ix
            freshId = mkSysLocal (fsLit pName) u ManyTy hsTy
        pure
            ParamEntry
                { peOrigVar = origVar
                , peFreshId = freshId
                , peName = pName
                , peHsType = hsTy
                , peReft = fmap ($ pName) mbRfFn
                }

-- ---------------------------------------------------------------------------
-- Rendering Type-Level Terms & Types into Liquid Haskell Refinement Syntax
-- ---------------------------------------------------------------------------

renderTypeAsLhExpr ::
    TcGblEnv ->
    SpecAuditEnv ->
    Map.Map Var ParamEntry ->
    (Id -> TcM ()) ->
    (String -> String -> TcM ()) ->
    Type ->
    TcM (Either String String)
renderTypeAsLhExpr tcg auditEnv paramMap recordLogicFn recordTnSub = go
  where
    rdrEnv = tcg_rdr_env tcg

    go ty0 =
        case coreFullView ty0 of
            CastTy t _ -> go t
            TermVarTy v ->
                case Map.lookup v paramMap of
                    Just pe -> pure (Right (peName pe))
                    Nothing -> pure (Left ("Unbound term variable in Liquid obligation: " ++ getOccString v))
            TyVarTy tv ->
                case Map.lookup tv paramMap of
                    Just pe -> pure (Right (peName pe))
                    Nothing -> pure (Left ("Unsupported type variable in Liquid obligation: " ++ getOccString tv))
            LitTy (NumTyLit n) -> pure (Right (show n))
            LitTy (StrTyLit fs) -> pure (Right (show (unpackFS fs)))
            TermAppTy fnId argTy -> do
                recordLogicFn fnId
                eArg <- go argTy
                let fnStr = renderInScopeValName rdrEnv (idName fnId)
                pure (fmap (\a -> "(" ++ fnStr ++ " " ++ a ++ ")") eArg)
            AppTy t1 t2 -> do
                r1 <- go t1
                r2 <- go t2
                pure (liftA2 (\a b -> "(" ++ a ++ " " ++ b ++ ")") r1 r2)
            TyConApp tc args
                | Just (opKind, [a, b]) <- matchTypeNatOp tc args -> do
                    rA <- go a
                    rB <- go b
                    case opKind of
                        TnAdd -> pure (liftA2 (\x y -> "(" ++ x ++ " + " ++ y ++ ")") rA rB)
                        TnMul -> pure (liftA2 (\x y -> "(" ++ x ++ " * " ++ y ++ ")") rA rB)
                        TnSub ->
                            case (rA, rB) of
                                (Right x, Right y) -> do
                                    recordTnSub x y
                                    pure (Right ("(__lh_typenat_sub " ++ x ++ " " ++ y ++ ")"))
                                _ ->
                                    pure (liftA2 (\x y -> "(__lh_typenat_sub " ++ x ++ " " ++ y ++ ")") rA rB)
                | Just dc <- isPromotedDataCon_maybe tc -> do
                    let arity = dataConSourceArity dc
                        valArgs = drop (length args - arity) args
                    eArgs <- mapM go valArgs
                    pure $ do
                        argStrs <- sequence eArgs
                        Right (renderDataConApp rdrEnv dc argStrs)
                | isPromotedTermFamily tc -> do
                    mbFnId <- resolvePromotedFunId tcg auditEnv tc
                    case mbFnId of
                        Nothing ->
                            pure (Left ("Could not resolve term function for type family '" ++ getOccString tc ++ "'"))
                        Just fnId -> do
                            recordLogicFn fnId
                            let visArgs = extractVisibleTyConArgs tc args
                            eArgs <- mapM go visArgs
                            let fnStr = renderInScopeValName rdrEnv (idName fnId)
                            pure $ do
                                argStrs <- sequence eArgs
                                Right $
                                    if null argStrs
                                        then fnStr
                                        else "(" ++ unwords (fnStr : argStrs) ++ ")"
            other ->
                pure (Left ("Unsupported Dependent Haskell type index in Liquid obligation: " ++ showSDocUnsafe (ppr other)))

data TypeNatOp = TnAdd | TnSub | TnMul

matchTypeNatOp :: TyCon -> [Type] -> Maybe (TypeNatOp, [Type])
matchTypeNatOp tc [a, b] = do
    mod0 <- nameModule_maybe (tyConName tc)
    let modStr = moduleNameString (moduleName mod0)
        occ = getOccString (tyConName tc)
    if modStr `elem` ["GHC.Internal.TypeNats", "GHC.TypeNats", "GHC.TypeLits", "GHC.Internal.TypeLits"]
        then case occ of
            "+" -> Just (TnAdd, [a, b])
            "*" -> Just (TnMul, [a, b])
            "-" -> Just (TnSub, [a, b])
            _ -> Nothing
        else Nothing
matchTypeNatOp _ _ = Nothing

renderDataConApp :: GlobalRdrEnv -> DataCon -> [String] -> String
renderDataConApp rdrEnv dc argStrs
    | dc == trueDataCon = "True"
    | dc == falseDataCon = "False"
    | dc == unitDataCon = "()"
    | dc == nilDataCon = "[]"
    | dc == consDataCon, [h, t] <- argStrs = "(" ++ h ++ " : " ++ t ++ ")"
    | isTupleDataCon dc = "(" ++ intercalate ", " argStrs ++ ")"
    | otherwise =
        let dcStr = renderInScopeValName rdrEnv (dataConName dc)
         in if null argStrs
                then dcStr
                else "(" ++ unwords (dcStr : argStrs) ++ ")"

renderHsTypeForLh :: GlobalRdrEnv -> Type -> Either String String
renderHsTypeForLh rdrEnv = go False
  where
    go paren ty0 =
        case coreFullView ty0 of
            TyVarTy tv -> Right (getOccString tv)
            FunTy _ _ _ a b ->
                let wrap s = if paren then "(" ++ s ++ ")" else s
                 in liftA2 (\sa sb -> wrap (sa ++ " -> " ++ sb)) (go True a) (go False b)
            DepFunTy _ x b ->
                let wrap s = if paren then "(" ++ s ++ ")" else s
                 in liftA2 (\sa sb -> wrap (sa ++ " -> " ++ sb)) (go True (varType x)) (go False b)
            TyConApp tc args
                | tc == unitTyCon -> Right "()"
                | tc == listTyCon
                , [elemTy] <- args ->
                    fmap (\e -> "[" ++ e ++ "]") (go False elemTy)
                | isBoxedTupleTyCon tc ->
                    fmap (\es -> "(" ++ intercalate ", " es ++ ")") (mapM (go False) args)
                | tc == intTyCon -> Right "Int"
                | tc == boolTyCon -> Right "Bool"
                | tc == charTyCon -> Right "Char"
                | getOccString (tyConName tc) `elem` ["Integer", "Word", "Double", "Float"] ->
                    Right (getOccString (tyConName tc))
                | tyConName tc == naturalTyConName -> Right "{ v : Int | v >= 0 }"
                | otherwise -> do
                    -- Keep only LiftedType-kinded arguments in Liquid Haskell surface types
                    let typeArgs = [a | a <- args, tcIsLiftedTypeKind (typeKind a)]
                    argStrs <- mapM (go True) typeArgs
                    let tcStr = renderInScopeTyConName rdrEnv (tyConName tc)
                        raw = unwords (tcStr : argStrs)
                    Right (if paren && not (null argStrs) then "(" ++ raw ++ ")" else raw)
            other ->
                Left ("Unsupported parameter type in Liquid obligation: " ++ showSDocUnsafe (ppr other))

renderInScopeValName :: GlobalRdrEnv -> Name -> String
renderInScopeValName rdrEnv nm =
    case lookupGRE_Name rdrEnv nm of
        Just gre -> pickValRdr rdrEnv gre (greRdrNames gre)
        Nothing -> getOccString nm
  where
    pickValRdr env gre rdrs =
        let unquals = [r | r@(Unqual _) <- rdrs, isUnambiguous r env gre]
            quals = [r | r@(Qual _ _) <- rdrs, isUnambiguous r env gre]
         in case unquals ++ quals ++ rdrs of
                Unqual occ : _ -> occNameString occ
                Qual m occ : _ -> moduleNameString m ++ "." ++ occNameString occ
                _ -> getOccString nm

renderInScopeTyConName :: GlobalRdrEnv -> Name -> String
renderInScopeTyConName rdrEnv nm =
    case lookupGRE_Name rdrEnv nm of
        Just gre -> pickTcRdr rdrEnv gre (greRdrNames gre)
        Nothing -> getOccString nm
  where
    -- Always prefer a qualified module prefix for 'Nat' so local/imported
    -- algebraic 'data Nat' never collides with GHC.Types_LHAssumptions's
    -- built-in 'type Nat = {v:Int | v >= 0}' alias.
    forceQual = getOccString nm == "Nat"
    pickTcRdr env gre rdrs =
        let unquals = [r | not forceQual, r@(Unqual _) <- rdrs, isUnambiguous r env gre]
            quals = [r | r@(Qual _ _) <- rdrs, isUnambiguous r env gre]
         in case unquals ++ quals of
                Unqual occ : _ -> occNameString occ
                Qual m occ : _ -> moduleNameString m ++ "." ++ occNameString occ
                []
                    | forceQual
                    , Just m <- nameModule_maybe nm ->
                        moduleNameString (moduleName m) ++ "." ++ getOccString nm
                _ ->
                    case rdrs of
                        Unqual occ : _ -> occNameString occ
                        Qual m occ : _ -> moduleNameString m ++ "." ++ occNameString occ
                        _ -> getOccString nm

isUnambiguous :: RdrName -> GlobalRdrEnv -> GlobalRdrElt -> Bool
isUnambiguous rdr env targetGre =
    case lookupGRE env (LookupRdrName rdr SameNameSpace) of
        [g] -> greName g == greName targetGre
        _ -> False

-- ---------------------------------------------------------------------------
-- Translating 'byLiquid' / 'liquidAssume' Proof Terms to GHC Core + Auditing
-- ---------------------------------------------------------------------------

translateProofToCore ::
    TcGblEnv ->
    SpecAuditEnv ->
    SrcSpan ->
    Bool ->
    Map.Map Var ParamEntry ->
    Type ->
    TcM (Either String CoreExpr)
translateProofToCore tcg auditEnv sp allowAssumed paramMap prfTy = do
    eSteps <- collectProofSteps prfTy
    case eSteps of
        Left err -> pure (Left err)
        Right steps -> do
            let thisMod = tcg_mod tcg
            auditErrors <- fmap catMaybes $ forM steps $ \(fnId, _) ->
                auditLemmaCall auditEnv allowAssumed fnId
            case auditErrors of
                errMsg : _ -> do
                    LHLog.addTcRnUnknownMessages [(sp, PJ.text errMsg)]
                    liftIO (markAuditFailed thisMod)
                    pure (Right (Var unitDataConId))
                [] -> do
                    binds <- forM steps $ \(_fnId, callExpr) -> do
                        u <- newUnique
                        let bndr = mkSysLocal (fsLit "_lh_prf") u ManyTy (exprType callExpr)
                        pure (bndr, callExpr)
                    pure
                        ( Right
                            ( foldr
                                (\(b, rhs) body -> Let (NonRec b rhs) body)
                                (Var unitDataConId)
                                binds
                            )
                        )
  where
    collectProofSteps :: Type -> TcM (Either String [(Id, CoreExpr)])
    collectProofSteps ty0 =
        case coreFullView ty0 of
            CastTy t _ -> collectProofSteps t
            TyConApp tc []
                | Just dc <- isPromotedDataCon_maybe tc
                , dc == unitDataCon ->
                    pure (Right [])
            TyConApp tc args
                | isPromotedTermFamily tc -> do
                    mbFnId <- resolvePromotedFunId tcg auditEnv tc
                    case mbFnId of
                        Nothing ->
                            pure (Left ("Cannot import Liquid proof: unknown function '" ++ cleanPromotedOcc (getOccString tc) ++ "'"))
                        Just fnId -> do
                            let occ = getOccString fnId
                                visArgs = extractVisibleTyConArgs tc args
                            case visArgs of
                                [lhsPrf, rhsPrf]
                                    | occ `elem` ["?", "&&&", "withProof", "const"] -> do
                                        r1 <- collectProofSteps lhsPrf
                                        r2 <- collectProofSteps rhsPrf
                                        pure (liftA2 (++) r1 r2)
                                []
                                    | occ == "trivial" ->
                                        pure (Right [])
                                _ -> do
                                    eCall <- buildPromotedCallCore fnId tc args
                                    pure (fmap (\c -> [(fnId, c)]) eCall)
            other ->
                pure
                    ( Left
                        ( "Cannot import Liquid proof: expected a lemma application or '(?)' chain, got "
                            ++ showSDocUnsafe (ppr other)
                        )
                    )

    buildPromotedCallCore :: Id -> TyCon -> [Type] -> TcM (Either String CoreExpr)
    buildPromotedCallCore fnId tc args = do
        let bndrs = tyConBinders tc
            paired = zip bndrs args
            extraArgs = drop (length bndrs) args
        eCoreArgs <- forM paired $ \(bndr, argTy) ->
            if isInvisibleTyConBinder bndr
                then pure (Right (Type (substValueSkolems argTy)))
                else typeArgToCoreExpr argTy
        eExtra <- mapM typeArgToCoreExpr extraArgs
        pure $ do
            cArgs1 <- sequence eCoreArgs
            cArgs2 <- sequence eExtra
            Right (mkCoreApps (Var fnId) (cArgs1 ++ cArgs2))

    typeArgToCoreExpr :: Type -> TcM (Either String CoreExpr)
    typeArgToCoreExpr ty0 =
        case coreFullView ty0 of
            CastTy t _ -> typeArgToCoreExpr t
            TermVarTy v ->
                case Map.lookup v paramMap of
                    Just pe -> pure (Right (Var (peFreshId pe)))
                    Nothing -> pure (Left ("Unbound variable in Liquid proof argument: " ++ getOccString v))
            TyVarTy tv ->
                case Map.lookup tv paramMap of
                    Just pe -> pure (Right (Var (peFreshId pe)))
                    Nothing -> pure (Left ("Unsupported type variable in Liquid proof argument: " ++ getOccString tv))
            LitTy (NumTyLit n) -> do
                hscEnv <- getTopEnv
                pure (Right (mkIntExpr (targetPlatform (hsc_dflags hscEnv)) n))
            TermAppTy fnId argTy -> do
                eArg <- typeArgToCoreExpr argTy
                pure (fmap (App (Var fnId)) eArg)
            TyConApp tc args
                | Just dc <- isPromotedDataCon_maybe tc -> do
                    let (univTvs, exTvs, eqSpec, theta, _, _) = dataConFullSig dc
                        nUniv = length univTvs
                        arity = dataConSourceArity dc
                    if not (null exTvs && null eqSpec && null theta) || length args < nUniv + arity
                        then pure (Left ("Unsupported GADT constructor in Liquid proof argument: " ++ getOccString dc))
                        else do
                            let univArgs = map substValueSkolems (take nUniv args)
                                valArgs = drop (length args - arity) args
                            eVals <- mapM typeArgToCoreExpr valArgs
                            pure (fmap (\vs -> mkCoreConApps dc (map Type univArgs ++ vs)) (sequence eVals))
                | isPromotedTermFamily tc -> do
                    mbFnId <- resolvePromotedFunId tcg auditEnv tc
                    case mbFnId of
                        Nothing ->
                            pure (Left ("Unknown function in Liquid proof argument: " ++ cleanPromotedOcc (getOccString tc)))
                        Just fnId -> buildPromotedCallCore fnId tc args
            other ->
                pure (Left ("Unsupported argument in Liquid proof call: " ++ showSDocUnsafe (ppr other)))

    substValueSkolems :: Type -> Type
    substValueSkolems ty0 =
        case coreFullView ty0 of
            TyVarTy tv
                | Just pe <- Map.lookup tv paramMap -> peHsType pe
            TyConApp tc ts -> TyConApp tc (map substValueSkolems ts)
            AppTy a b -> AppTy (substValueSkolems a) (substValueSkolems b)
            FunTy af ma m a b -> FunTy af ma m (substValueSkolems a) (substValueSkolems b)
            other -> other

auditLemmaCall :: SpecAuditEnv -> Bool -> Id -> TcM (Maybe String)
auditLemmaCall auditEnv allowAssumed fnId = do
    let nm = idName fnId
        occ = getOccString fnId
        isLocal = Map.member nm (saeLocalBindIds auditEnv)
        isAssumed =
            (isLocal && occ `Set.member` saeAssumedOccs auditEnv)
                || nm `Set.member` saeAssumedSpecs auditEnv
        isVerified =
            (isLocal && occ `Set.member` saeVerifiedOccs auditEnv)
                || nm `Set.member` saeVerifiedSpecs auditEnv
    if isAssumed && not allowAssumed
        then
            pure
                ( Just
                    ( "Liquid specification '"
                        ++ occ
                        ++ "' is marked 'assume' (unverified); use 'liquidAssume' to opt in explicitly"
                    )
                )
        else
            if not isAssumed && not isVerified
                then
                    pure
                        ( Just
                            ( "No verified '{-@ "
                                ++ occ
                                ++ " :: ... @-}' Liquid specification is in scope for '"
                                ++ occ
                                ++ "'"
                            )
                        )
                else pure Nothing

-- ---------------------------------------------------------------------------
-- Resolving T:/U: Families, Auto-Reflection, and TypeNats Subtraction Helper
-- ---------------------------------------------------------------------------

isPromotedTermFamily :: TyCon -> Bool
isPromotedTermFamily tc =
    let s = getOccString (tyConName tc)
     in "T:" `isPrefixOf` s || "U:" `isPrefixOf` s

extractVisibleTyConArgs :: TyCon -> [Type] -> [Type]
extractVisibleTyConArgs tc args =
    let bndrs = tyConBinders tc
        visFromBndrs =
            [ arg
            | (bndr, arg) <- zip bndrs args
            , not (isInvisibleTyConBinder bndr)
            ]
        trailing = drop (length bndrs) args
     in visFromBndrs ++ trailing

resolvePromotedFunId :: TcGblEnv -> SpecAuditEnv -> TyCon -> TcM (Maybe Id)
resolvePromotedFunId tcg auditEnv tc = do
    let rawOcc = getOccString (tyConName tc)
    case parseUImpName rawOcc of
        Just (unitStr, modStr, varOcc) -> do
            let impMod = mkModule (stringToUnit unitStr) (mkModuleName modStr)
            lookupModuleFunId auditEnv impMod varOcc
        Nothing -> do
            let varOcc = cleanPromotedOcc rawOcc
            case nameModule_maybe (tyConName tc) of
                Just defMod
                    | defMod /= tcg_mod tcg -> do
                        mbExt <- lookupModuleFunId auditEnv defMod varOcc
                        case mbExt of
                            Just hit -> pure (Just hit)
                            Nothing -> lookupInRdrEnv tcg auditEnv varOcc
                _ -> lookupInRdrEnv tcg auditEnv varOcc
  where
    parseUImpName s
        | Just rest1 <- stripPref "U:@" s
        , (unitStr, ':' : rest2) <- break (== ':') rest1
        , (modStr, ':' : varOcc) <- break (== ':') rest2
        , not (null unitStr)
        , not (null modStr)
        , not (null varOcc) =
            Just (unitStr, modStr, varOcc)
        | otherwise = Nothing

    stripPref p s
        | p `isPrefixOf` s = Just (drop (length p) s)
        | otherwise = Nothing

lookupModuleFunId :: SpecAuditEnv -> Module -> String -> TcM (Maybe Id)
lookupModuleFunId auditEnv mod0 occ = do
    nm <- lookupOrig mod0 (mkVarOcc occ)
    case Map.lookup nm (saeLocalBindIds auditEnv) of
        Just localId -> pure (Just localId)
        Nothing -> do
            mbLocalTc <- tcLookupIdMaybe nm
            case mbLocalTc of
                Just i -> pure (Just i)
                Nothing -> do
                    mbGlobal <- tryTcDiscardingErrs (pure Nothing) (Just <$> tcLookupGlobal nm)
                    pure $ case mbGlobal of
                        Just (AnId i) -> Just i
                        _ -> Nothing

lookupInRdrEnv :: TcGblEnv -> SpecAuditEnv -> String -> TcM (Maybe Id)
lookupInRdrEnv tcg auditEnv occ = do
    let localHits =
            [ i
            | (nm, i) <- Map.toList (saeLocalBindIds auditEnv)
            , getOccString nm == occ
            ]
    case localHits of
        i : _ -> pure (Just i)
        [] ->
            case lookupGRE (tcg_rdr_env tcg) (LookupRdrName (mkVarUnqual (fsLit occ)) SameNameSpace) of
                gre : _ -> do
                    let nm = greName gre
                    mbGlobal <- tryTcDiscardingErrs (pure Nothing) (Just <$> tcLookupGlobal nm)
                    pure $ case mbGlobal of
                        Just (AnId i) -> Just i
                        _ -> Nothing
                [] -> pure Nothing

buildAutoReflectComments ::
    TcGblEnv ->
    SpecAuditEnv ->
    [Id] ->
    TcM [SpecComment]
buildAutoReflectComments tcg auditEnv fnIds = do
    let rdrEnv = tcg_rdr_env tcg
        pos = dummyPos "<dependent-liquid-bridge>"
    fmap concat $ forM fnIds $ \fnId -> do
        let nm = idName fnId
            occ = getOccString fnId
            isLocal = Map.member nm (saeLocalBindIds auditEnv)
            alreadyKnown =
                nm `Set.member` saeKnownLogicNames auditEnv
                    || maybe
                        False
                        (\m -> (moduleName m, occ) `Set.member` saeKnownLogicModOccs auditEnv)
                        (nameModule_maybe nm)
                    || (isLocal && occ `Set.member` saeKnownLogicOccs auditEnv)
                    || isWiredInPrimOp fnId
        if alreadyKnown
            then pure []
            else do
                let rdrStr = renderInScopeValName rdrEnv nm
                    noInline = isNoInlinePragma (idInlinePragma fnId)
                    canReflect =
                        not noInline
                            && (isLocal || hasUnfoldingCore fnId)
                if canReflect
                    then pure [SpecComment (pos, "reflect " ++ rdrStr)]
                    else case renderHsTypeForLh rdrEnv (varType fnId) of
                        Right tyStr ->
                            pure [SpecComment (pos, "measure " ++ rdrStr ++ " :: " ++ tyStr)]
                        Left _ -> pure []
  where
    hasUnfoldingCore v =
        case realIdUnfolding v of
            CoreUnfolding{} -> True
            _ -> False

    isWiredInPrimOp v =
        case nameModule_maybe (idName v) of
            Nothing -> False
            Just m ->
                let uStr = unitString (moduleUnit m)
                    occ = getOccString v
                 in any (`isPrefixOf` uStr) ["ghc-prim", "ghc-internal", "base"]
                        && occ `elem` ["+", "-", "*", "negate", "div", "mod", "quot", "rem", "==", "/=", "<", "<=", ">", ">=", "&&", "||", "not"]

{- | Mark unannotated, non-reflected recursive runtime functions as @lazy@ so
enabling @-fplugin=Dependent.Plugin.Liquid@ on a module with general-recursive
@IO@ or runtime code does not fail Liquid Haskell's termination checker, while
still enforcing termination on all @{\-\@ ... \@-\}@ specifications and reflected
functions.
-}
buildAutoLazyComments ::
    TcGblEnv ->
    SpecAuditEnv ->
    Map.Map Name Id ->
    [CoreBind] ->
    [SpecComment]
buildAutoLazyComments tcg auditEnv usedFuns binds =
    [ SpecComment (pos, "lazy " ++ rdrStr)
    | cb <- binds
    , bindHasRecursion cb
    , b <- bindersOf cb
    , let nm = idName b
          occ = getOccString b
          rdrStr = renderInScopeValName rdrEnv nm
    , isUserIdent occ
    , not (occ `Set.member` saeVerifiedOccs auditEnv)
    , not (occ `Set.member` saeAssumedOccs auditEnv)
    , not (Map.member nm usedFuns)
    , not (nm `Set.member` saeKnownLogicNames auditEnv)
    ]
  where
    rdrEnv = tcg_rdr_env tcg
    pos = dummyPos "<dependent-liquid-lazy>"

    isUserIdent [] = False
    isUserIdent (c : cs) =
        ((c >= 'a' && c <= 'z') || c == '_')
            && all (\x -> isAlphaNum x || x == '_' || x == '\'') cs

    bindHasRecursion (Rec _) = True
    bindHasRecursion (NonRec _ rhs) = exprHasRec rhs

    exprHasRec (Let (Rec _) _) = True
    exprHasRec (Let (NonRec _ r) body) = exprHasRec r || exprHasRec body
    exprHasRec (Lam _ body) = exprHasRec body
    exprHasRec (App f a) = exprHasRec f || exprHasRec a
    exprHasRec (Case scr _ _ alts) = exprHasRec scr || any (\(Alt _ _ b) -> exprHasRec b) alts
    exprHasRec (Cast e _) = exprHasRec e
    exprHasRec (Tick _ e) = exprHasRec e
    exprHasRec (Pack _ _ e) = exprHasRec e
    exprHasRec (Unpack _ _ e1 e2) = exprHasRec e1 || exprHasRec e2
    exprHasRec _ = False

mkTypeNatSubHelper :: Module -> TcM Id
mkTypeNatSubHelper thisMod = do
    uFn <- newUnique
    let fnName = mkExternalName uFn thisMod (mkVarOcc "__lh_typenat_sub") noSrcSpan
        fnTy =
            mkVisFunTy unmatchableDataConTy ManyTy intTy $
                mkVisFunTy unmatchableDataConTy ManyTy intTy intTy
        fnId0 = mkLocalVar VanillaId fnName ManyTy fnTy vanillaIdInfo
    pure (setIdExported (fnId0 `setInlinePragma` neverInlinePragma))

buildTypeNatSubArtifacts :: Id -> ([CoreBind], [SpecComment])
buildTypeNatSubArtifacts fnId =
    let xBndr = mkTemplateLocal 1 intTy
        yBndr = mkTemplateLocal 2 intTy
        rhs = mkLams [xBndr, yBndr] (Var xBndr)
        pos = dummyPos "<typenat-sub>"
        spec =
            SpecComment
                ( pos
                , "measure __lh_typenat_sub :: Int -> Int -> Int"
                )
     in ([NonRec fnId rhs], [spec])

wrapSourceNote :: SrcSpan -> CoreExpr -> CoreExpr
wrapSourceNote (RealSrcSpan rsp _) e =
    Tick (SourceNote rsp (LexicalFastString (fsLit "Dependent.Liquid"))) e
wrapSourceNote _ e = e

spanToSourcePos :: ModSummary -> SrcSpan -> SourcePos
spanToSourcePos _ (RealSrcSpan rsp _) = LHMisc.realSrcSpanSourcePos rsp
spanToSourcePos ms _ = safeSourcePos (fromMaybe "<unknown>" (ml_hs_file (ms_location ms))) 1 1
