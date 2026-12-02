{-# LANGUAGE LambdaCase #-}

{- |
Module      : Dependent.Plugin.Refined.TcPlugin
Description : Layer 3 liquid-fixpoint SMT TcPlugin for Valid, SmtEq, and LiquidChc
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Discharges @Valid@, @SmtEq@, and @Valid (Sub a p q)@ constraints via
@liquid-fixpoint@'s SMT backend with zero-reflect @SourceTable@ / Core-unfolding
PLE and totality gating, reports counterexamples on refutation, and hands
@LiquidChc@ obligations off to the Layer 4 Core Horn pass.
-}
module Dependent.Plugin.Refined.TcPlugin (
    -- * Layer 3 TcPlugin
    refinedTcPlugin,

    -- * Layer 3 -> Layer 4 CHC obligation handoff
    PendingChcObligation (..),
    clearModuleChcObligations,
    recordChcObligation,
    takeChcObligations,
) where

import Control.Monad (forM, when)
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef)
import Data.List (intercalate)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes, mapMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Word (Word64)
import System.IO (hPutStrLn, stderr)
import System.IO.Unsafe (unsafePerformIO)

import Dependent.Plugin.Refined.Smt (
    RefinedPluginOpts (..),
    SmtResult (..),
    checkValidityFixpoint,
    ensureZ3OnPath,
 )
import Dependent.Plugin.Refined.Translate (
    TransEnv (..),
    TransM,
    TransState (..),
    checkTypeTotality,
    closedFamilyAxiomMaybe,
    emptyTransState,
    isPromotedTermFamily,
    registerTypedVar,
    resolvePromotedFunId,
    runTransM,
    translateGivenCt,
    translatePredApp,
    translateType,
 )

import Language.Fixpoint.Types qualified as F

import GHC.Core.Class (Class, classMethods, className, classTyCon)
import GHC.Core.Coercion.Axiom (
    coAxBranchLHS,
    coAxBranchRHS,
    coAxiomBranches,
    fromBranches,
 )
import GHC.Core.Predicate (EqRel (NomEq), Pred (ClassPred, EqPred), classifyPredType)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Rep (Type (..), UnivCoProvenance (..))
import GHC.Data.Strict qualified as Strict
import GHC.Plugins hiding (TcPlugin, msg, (<>))
import GHC.Tc.Errors.Types (TcRnMessage (TcRnUnknownMessage))
import GHC.Tc.Plugin (tcPluginIO)
import GHC.Tc.Types (
    TcGblEnv (..),
    TcM,
    TcPlugin (..),
    TcPluginM,
    TcPluginSolveResult (..),
    unsafeTcPluginTcM,
 )
import GHC.Tc.Types.Constraint (Ct, ctEvCoercion, ctEvidence, ctLoc, ctPred)
import GHC.Tc.Types.CtLoc (ctLocOrigin, ctLocSpan)
import GHC.Tc.Types.Evidence (EvBindsVar, EvTerm (EvExpr))
import GHC.Tc.Types.Origin (CtOrigin (ExprHoleOrigin))
import GHC.Tc.Utils.Monad (addErrAt, getGblEnv)
import GHC.Types.Error (mkPlainError, mkSimpleUnknownDiagnostic, noHints)
import GHC.Types.Unique (getKey)

-- ---------------------------------------------------------------------------
-- Layer 3 -> Layer 4 CHC obligation registry
-- ---------------------------------------------------------------------------

{- | A @LiquidChc a p@ obligation recorded during typechecking for verification
by the Layer 4 Core Horn pass before code generation.
-}
data PendingChcObligation = PendingChcObligation
    { pcoModule :: !Module
    , pcoSpan :: !RealSrcSpan
    , pcoCarrier :: !Type
    , pcoPred :: !Type
    , pcoGivenPreds :: ![Type]
    }

{-# NOINLINE globalChcRegistry #-}
globalChcRegistry :: IORef (Map Module [PendingChcObligation])
globalChcRegistry = unsafePerformIO (newIORef Map.empty)

-- | Clear any pending CHC obligations for a module at the start of typechecking.
clearModuleChcObligations :: Module -> IO ()
clearModuleChcObligations m =
    atomicModifyIORef' globalChcRegistry (\mp -> (Map.delete m mp, ()))

-- | Record a pending CHC obligation (deduplicated by span, carrier, and predicate).
recordChcObligation :: PendingChcObligation -> IO ()
recordChcObligation ob =
    atomicModifyIORef' globalChcRegistry $ \mp ->
        let existing = Map.findWithDefault [] (pcoModule ob) mp
            dup =
                any
                    ( \e ->
                        pcoSpan e == pcoSpan ob
                            && pcoCarrier e `eqType` pcoCarrier ob
                            && pcoPred e `eqType` pcoPred ob
                    )
                    existing
            updated = if dup then existing else existing ++ [ob]
         in (Map.insert (pcoModule ob) updated mp, ())

-- | Take and remove all recorded CHC obligations for a module.
takeChcObligations :: Module -> IO [PendingChcObligation]
takeChcObligations m =
    atomicModifyIORef' globalChcRegistry $ \mp ->
        (Map.delete m mp, Map.findWithDefault [] m mp)

-- ---------------------------------------------------------------------------
-- Plugin state
-- ---------------------------------------------------------------------------

data PluginState = PluginState
    { psOpts :: !RefinedPluginOpts
    , psReported :: !(IORef (Set (RealSrcSpan, String)))
    }

-- | Build the Layer 3 @TcPlugin@.
refinedTcPlugin :: RefinedPluginOpts -> TcPlugin
refinedTcPlugin opts =
    TcPlugin
        { tcPluginInit = initState opts
        , tcPluginSolve = solveRefined
        , tcPluginRewrite = \_ -> emptyUFM
        , tcPluginPostTc = \_ -> pure ()
        , tcPluginShutdown = \_ -> pure ()
        }

initState :: RefinedPluginOpts -> TcPluginM PluginState
initState opts = do
    curMod <- unsafeTcPluginTcM (tcg_mod <$> getGblEnv)
    tcPluginIO $ do
        clearModuleChcObligations curMod
        ensureZ3OnPath opts
    repRef <- tcPluginIO (newIORef Set.empty)
    pure PluginState{psOpts = opts, psReported = repRef}

reflDataConFromClass :: Class -> Maybe DataCon
reflDataConFromClass cls = case classMethods cls of
    (methId : _) ->
        let (_, _, resTy) = splitPiTys (idType methId)
         in case splitTyConApp_maybe (coreFullView resTy) of
                Just (eqTc, _) -> tyConSingleDataCon_maybe eqTc
                Nothing -> Nothing
    [] -> Nothing

isPrimName :: String -> Name -> Bool
isPrimName expectedOcc nm =
    occNameString (nameOccName nm) == expectedOcc
        && maybe
            False
            ((== "Dependent.Refined.Primitives") . moduleNameString . moduleName)
            (nameModule_maybe nm)

-- ---------------------------------------------------------------------------
-- Constraint classification and solving
-- ---------------------------------------------------------------------------

data RefinedGoal
    = GoalValidSub !Ct !Class !Type !Type !Type !Type
    | GoalValid !Ct !Class !Type
    | GoalSmtEq !Ct !Class !Type !Type !Type
    | GoalLiquidChc !Ct !Class !Type !Type

classifyGoal :: Ct -> Maybe RefinedGoal
classifyGoal ct = case classifyPredType (ctPred ct) of
    ClassPred cls [bTy]
        | isPrimName "Valid" (className cls) ->
            case splitTyConApp_maybe (coreFullView bTy) of
                Just (tc, [aTy, pTy, qTy])
                    | isPrimName "Sub" (tyConName tc) ->
                        Just (GoalValidSub ct cls bTy aTy pTy qTy)
                _ -> Just (GoalValid ct cls bTy)
    ClassPred cls [kTy, xTy, yTy]
        | isPrimName "SmtEq" (className cls) ->
            Just (GoalSmtEq ct cls kTy xTy yTy)
    ClassPred cls [aTy, pTy]
        | isPrimName "LiquidChc" (className cls) ->
            Just (GoalLiquidChc ct cls aTy pTy)
    _ -> Nothing

isSpeculativeHoleCt :: Ct -> Bool
isSpeculativeHoleCt ct = case ctLocOrigin (ctLoc ct) of
    ExprHoleOrigin _ -> True
    _ -> False

solveRefined :: PluginState -> EvBindsVar -> [Ct] -> [Ct] -> TcPluginM TcPluginSolveResult
solveRefined st _evBindsVar givens wanteds
    | null wanteds = pure (TcPluginOk [] [])
    | otherwise = do
        let goals = mapMaybe classifyGoal wanteds
        if null goals
            then pure (TcPluginOk [] [])
            else do
                outcomes <- forM goals (solveOneGoal st givens)
                let bads = [ct | Left ct <- outcomes]
                    solved = [pair | Right (Just pair) <- outcomes]
                if not (null bads)
                    then pure (TcPluginContradiction bads)
                    else pure (TcPluginOk solved [])

solveOneGoal :: PluginState -> [Ct] -> RefinedGoal -> TcPluginM (Either Ct (Maybe (EvTerm, Ct)))
solveOneGoal st givens = \case
    GoalLiquidChc ct cls aTy pTy
        | isSpeculativeHoleCt ct -> pure (Right Nothing)
        | otherwise -> solveLiquidChc st cls givens ct aTy pTy
    GoalValidSub ct cls bTy aTy pTy qTy ->
        solveValidSub st cls givens ct bTy aTy pTy qTy
    GoalValid ct cls bTy ->
        solveValid st cls givens ct bTy
    GoalSmtEq ct cls kTy xTy yTy ->
        solveSmtEq st cls givens ct kTy xTy yTy

solveLiquidChc ::
    PluginState -> Class -> [Ct] -> Ct -> Type -> Type -> TcPluginM (Either Ct (Maybe (EvTerm, Ct)))
solveLiquidChc st chcCls givens ct aTy pTy = do
    totOk <- unsafeTcPluginTcM (getGblEnv >>= \tcg -> checkTypeTotality (psOpts st) tcg pTy)
    case totOk of
        Left err -> reportAndSuppress st ct ("LiquidChc totality check failed: " ++ err)
        Right () -> do
            curMod <- unsafeTcPluginTcM (tcg_mod <$> getGblEnv)
            tcPluginIO $
                recordChcObligation
                    PendingChcObligation
                        { pcoModule = curMod
                        , pcoSpan = ctLocSpan (ctLoc ct)
                        , pcoCarrier = aTy
                        , pcoPred = pTy
                        , pcoGivenPreds = map ctPred givens
                        }
            traceMsg st ("recorded LiquidChc obligation for " ++ showSDocUnsafe (ppr aTy <+> text ":|" <+> ppr pTy))
            pure (Right (Just (buildChcDictEv chcCls aTy pTy, ct)))

solveValidSub ::
    PluginState ->
    Class ->
    [Ct] ->
    Ct ->
    Type ->
    Type ->
    Type ->
    Type ->
    TcPluginM (Either Ct (Maybe (EvTerm, Ct)))
solveValidSub st validCls givens ct bTy aTy pTy qTy = do
    let opts = psOpts st
        fuel = optPleDepth opts
    totOk <- unsafeTcPluginTcM $ do
        tcg <- getGblEnv
        checkTypeTotality opts tcg pTy >>= \case
            Left e -> pure (Left e)
            Right () -> checkTypeTotality opts tcg qTy
    case totOk of
        Left err -> handleFailure st ct ("Refinement subtyping rejected (totality): " ++ err)
        Right () -> do
            transRes <- runWithTcTrans st (Just validCls) (pTy : qTy : map ctPred givens) $ do
                gExprs <- catMaybes <$> mapM (translateGivenCt fuel) givens
                (xSym, _) <- registerTypedVar "x" aTy
                pExpr <- translatePredApp fuel aTy (F.EVar xSym) pTy
                qExpr <- translatePredApp fuel aTy (F.EVar xSym) qTy
                pure (pExpr : gExprs, qExpr)
            case transRes of
                Left err -> handleFailure st ct ("Refinement subtyping translation failed: " ++ err)
                Right ((hyps, goalExpr), transSt) ->
                    runAndDischargeValid st validCls givens ct bTy hyps goalExpr transSt

solveValid ::
    PluginState -> Class -> [Ct] -> Ct -> Type -> TcPluginM (Either Ct (Maybe (EvTerm, Ct)))
solveValid st validCls givens ct bTy = do
    let opts = psOpts st
        fuel = optPleDepth opts
    totOk <- unsafeTcPluginTcM (getGblEnv >>= \tcg -> checkTypeTotality opts tcg bTy)
    case totOk of
        Left err -> handleFailure st ct ("Refinement check rejected (totality): " ++ err)
        Right () -> do
            transRes <- runWithTcTrans st (Just validCls) (bTy : map ctPred givens) $ do
                gExprs <- catMaybes <$> mapM (translateGivenCt fuel) givens
                goalExpr <- translateType fuel bTy
                pure (gExprs, goalExpr)
            case transRes of
                Left err -> handleFailure st ct ("Refinement check translation failed: " ++ err)
                Right ((hyps, goalExpr), transSt) ->
                    runAndDischargeValid st validCls givens ct bTy hyps goalExpr transSt

solveSmtEq ::
    PluginState ->
    Class ->
    [Ct] ->
    Ct ->
    Type ->
    Type ->
    Type ->
    TcPluginM (Either Ct (Maybe (EvTerm, Ct)))
solveSmtEq st smtEqCls givens ct kTy xTy yTy = do
    let opts = psOpts st
        fuel = optPleDepth opts
    totOk <- unsafeTcPluginTcM $ do
        tcg <- getGblEnv
        checkTypeTotality opts tcg xTy >>= \case
            Left e -> pure (Left e)
            Right () -> checkTypeTotality opts tcg yTy
    case totOk of
        Left err -> handleFailure st ct ("SmtEq check rejected (totality): " ++ err)
        Right () -> do
            transRes <- runWithTcTrans st Nothing (xTy : yTy : map ctPred givens) $ do
                gExprs <- catMaybes <$> mapM (translateGivenCt fuel) givens
                ex <- translateType fuel xTy
                ey <- translateType fuel yTy
                pure (gExprs, F.PAtom F.Eq ex ey)
            case transRes of
                Left err -> handleFailure st ct ("SmtEq translation failed: " ++ err)
                Right ((hyps, goalExpr), transSt) -> do
                    res <- runFixpointValidity st transSt hyps goalExpr
                    case res of
                        SmtValid -> do
                            traceMsg st ("Fixpoint/Z3 proved SmtEq: " ++ showSDocUnsafe (ppr xTy <+> text "~" <+> ppr yTy))
                            case reflDataConFromClass smtEqCls of
                                Just reflDc -> do
                                    let deps = collectGivenEqCos givens
                                        co = mkUnivCo (PluginProv "dependent-refined-smt") deps Nominal xTy yTy
                                        ev = buildReflDictEv reflDc smtEqCls [kTy, xTy, yTy] kTy xTy yTy co
                                    pure (Right (Just (ev, ct)))
                                Nothing ->
                                    handleFailure st ct "Internal error: could not locate Refl DataCon from SmtEq"
                        SmtCounterexample assigns _ ->
                            handleFailure st ct (formatCounterexample (ctPred ct) transSt assigns)
                        SmtUnknown reason ->
                            handleFailure st ct ("Z3 returned unknown for " ++ showSDocUnsafe (ppr (ctPred ct)) ++ ": " ++ reason)
                        SmtError err ->
                            handleFailure st ct ("Z3 error for " ++ showSDocUnsafe (ppr (ctPred ct)) ++ ": " ++ err)

runAndDischargeValid ::
    PluginState ->
    Class ->
    [Ct] ->
    Ct ->
    Type ->
    [F.Expr] ->
    F.Expr ->
    TransState ->
    TcPluginM (Either Ct (Maybe (EvTerm, Ct)))
runAndDischargeValid st validCls givens ct bTy hyps goalExpr transSt = do
    res <- runFixpointValidity st transSt hyps goalExpr
    case res of
        SmtValid -> do
            traceMsg st ("Fixpoint/Z3 proved Valid: " ++ showSDocUnsafe (ppr bTy))
            case reflDataConFromClass validCls of
                Just reflDc -> do
                    let deps = collectGivenEqCos givens
                        trueTy = mkTyConTy promotedTrueDataCon
                        co = mkUnivCo (PluginProv "dependent-refined-smt") deps Nominal bTy trueTy
                        ev = buildReflDictEv reflDc validCls [bTy] boolTy bTy trueTy co
                    pure (Right (Just (ev, ct)))
                Nothing ->
                    handleFailure st ct "Internal error: could not locate Refl DataCon from Valid"
        SmtCounterexample assigns _ ->
            handleFailure st ct (formatCounterexample (ctPred ct) transSt assigns)
        SmtUnknown reason ->
            handleFailure st ct ("Z3 returned unknown for " ++ showSDocUnsafe (ppr (ctPred ct)) ++ ": " ++ reason)
        SmtError err ->
            handleFailure st ct ("Z3 error for " ++ showSDocUnsafe (ppr (ctPred ct)) ++ ": " ++ err)

runFixpointValidity :: PluginState -> TransState -> [F.Expr] -> F.Expr -> TcPluginM SmtResult
runFixpointValidity st transSt hyps goalExpr = do
    let vars = [(sym, sort) | (sym, (sort, _)) <- Map.toList (tsDeclaredVars transSt)]
        funs = Map.toList (tsDeclaredFuns transSt)
        axioms = reverse (tsAxioms transSt)
    traceMsg st ("Fixpoint SMT query: hyps=" ++ F.showpp hyps ++ " |- " ++ F.showpp goalExpr)
    tcPluginIO (checkValidityFixpoint (psOpts st) vars funs axioms hyps goalExpr)

runWithTcTrans ::
    PluginState -> Maybe Class -> [Type] -> TransM a -> TcPluginM (Either String (a, TransState))
runWithTcTrans st mbValidCls seedTypes action = do
    funMap <- unsafeTcPluginTcM (getGblEnv >>= \tcg -> collectPromotedFunIds tcg seedTypes)
    let tenv =
            TransEnv
                { teOpts = psOpts st
                , teLookupFunId = \tc -> pure (Map.lookup (getKey (getUnique tc)) funMap)
                , teValidCls = mbValidCls
                }
    tcPluginIO (runTransM tenv emptyTransState action)

collectPromotedFunIds :: TcGblEnv -> [Type] -> TcM (Map Word64 Id)
collectPromotedFunIds tcg = go Map.empty Set.empty
  where
    go acc _ [] = pure acc
    go acc seen (ty0 : rest) = case coreFullView ty0 of
        TyConApp tc args -> do
            let u = getKey (getUnique tc)
            (acc1, seen1, extra) <-
                if Set.member u seen
                    then pure (acc, seen, [])
                    else do
                        let seen' = Set.insert u seen
                        acc' <-
                            if isPromotedTermFamily tc
                                then maybe acc (\i -> Map.insert u i acc) <$> resolvePromotedFunId tcg tc
                                else pure acc
                        let branchTys = case closedFamilyAxiomMaybe tc of
                                Just ax -> concatMap (\br -> coAxBranchRHS br : coAxBranchLHS br) (fromBranches (coAxiomBranches ax))
                                Nothing -> []
                        pure (acc', seen', branchTys)
            go acc1 seen1 (args ++ extra ++ rest)
        AppTy f a -> go acc seen (f : a : rest)
        CastTy t _ -> go acc seen (t : rest)
        TermAppTy _ a -> go acc seen (a : rest)
        _ -> go acc seen rest

-- ---------------------------------------------------------------------------
-- Evidence construction and error reporting
-- ---------------------------------------------------------------------------

buildReflDictEv :: DataCon -> Class -> [Type] -> Type -> Type -> Type -> Coercion -> EvTerm
buildReflDictEv reflDc cls clsArgs kTy lhs rhs co =
    let reflExpr = mkCoreConApps reflDc [Type kTy, Type lhs, Type rhs, Coercion (mkSymCo co)]
        clsDc = tyConSingleDataCon (classTyCon cls)
     in EvExpr (mkCoreApps (Var (dataConWrapId clsDc)) (map Type clsArgs ++ [reflExpr]))

buildChcDictEv :: Class -> Type -> Type -> EvTerm
buildChcDictEv cls aTy pTy =
    let clsDc = tyConSingleDataCon (classTyCon cls)
     in EvExpr (mkCoreApps (Var (dataConWrapId clsDc)) [Type aTy, Type pTy, Var trueDataConId])

collectGivenEqCos :: [Ct] -> [Coercion]
collectGivenEqCos = mapMaybe $ \ct -> case classifyPredType (ctPred ct) of
    EqPred NomEq _ _ -> Just (ctEvCoercion (ctEvidence ct))
    _ -> Nothing

handleFailure :: PluginState -> Ct -> String -> TcPluginM (Either Ct (Maybe (EvTerm, Ct)))
handleFailure st ct errMsg
    | isSpeculativeHoleCt ct = pure (Left ct)
    | otherwise = reportAndSuppress st ct errMsg

reportAndSuppress :: PluginState -> Ct -> String -> TcPluginM (Either Ct (Maybe (EvTerm, Ct)))
reportAndSuppress st ct errMsg = do
    deferring <- unsafeTcPluginTcM (gopt Opt_DeferTypeErrors <$> getDynFlags)
    if deferring
        then pure (Right Nothing)
        else do
            let sp = ctLocSpan (ctLoc ct)
                key = (sp, showSDocUnsafe (ppr (ctPred ct)))
            already <- tcPluginIO (Set.member key <$> readIORef (psReported st))
            when (not already) $ do
                tcPluginIO (atomicModifyIORef' (psReported st) (\s -> (Set.insert key s, ())))
                unsafeTcPluginTcM
                    $ addErrAt (RealSrcSpan sp Strict.Nothing)
                    $ TcRnUnknownMessage (mkSimpleUnknownDiagnostic (mkPlainError noHints (text errMsg)))
            pure (Right (Just (EvExpr (mkRuntimeErrorApp tYPE_ERROR_ID (ctPred ct) errMsg), ct)))

formatCounterexample :: PredType -> TransState -> [(F.Symbol, String)] -> String
formatCounterexample predTy transSt assigns =
    let prettyPairs =
            [ prettyName ++ " = " ++ val
            | (sym, val) <- assigns
            , Just (_, prettyName) <- [Map.lookup sym (tsDeclaredVars transSt)]
            ]
        modelLine =
            if null prettyPairs
                then "  Counterexample found by Z3."
                else "  Counterexample: " ++ intercalate ", " prettyPairs
     in "Refinement check failed for: "
            ++ showSDocUnsafe (ppr predTy)
            ++ "\n"
            ++ modelLine

traceMsg :: PluginState -> String -> TcPluginM ()
traceMsg st msg =
    when (optTrace (psOpts st)) $
        tcPluginIO (hPutStrLn stderr ("[Refined.TcPlugin] " ++ msg))
