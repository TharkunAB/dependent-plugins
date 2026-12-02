{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

{- |
Module      : Dependent.Plugin.Refined.CoreChc
Description : Layer 4 read-only Core Horn / liquid-fixpoint pass for Liquid Type inference
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Read-only @installCoreToDos@ pass that walks freshly desugared GHC Core,
builds typed @liquid-fixpoint@ NNF Horn queries ("Language.Fixpoint.Horn.Types")
with KVars for unannotated local recursive functions, and solves them via
"Language.Fixpoint.Horn.Solve" before code generation. Returns @ModGuts@
unmodified.
-}
module Dependent.Plugin.Refined.CoreChc (
    runCoreChcPass,
) where

import Control.Monad (forM_, when)
import Data.HashMap.Strict qualified as HM
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Word (Word64)
import System.IO (hPutStrLn, stderr)

import Dependent.Plugin.Refined.Smt (
    ChcResult (..),
    IntMode (..),
    RefinedPluginOpts (..),
    defaultIntQualifiers,
    eBv64,
    eInt,
    fixSym,
    solveHornFixpoint,
 )
import Dependent.Plugin.Refined.TcPlugin (takeChcObligations)
import Dependent.Plugin.Refined.Translate (
    CoreSmtEnv,
    TransEnv (..),
    TransM,
    TransState (..),
    emptyCoreSmtEnv,
    emptyTransState,
    extendCoreSmtVar,
    isFixedIntType,
    isNonNegType,
    isPeanoNatTyCon,
    runTransM,
    sortOfType,
    translateCoreBinOp,
    translateCoreExpr,
    translateCoreLit,
    translateCoreUnaryOp,
    translatePredApp,
    translateType,
 )

import Language.Fixpoint.Horn.Types qualified as H
import Language.Fixpoint.Types qualified as F

import GHC.Core.Predicate (EqRel (NomEq), Pred (ClassPred, EqPred), classifyPredType, isDictId)
import GHC.Core.Subst qualified as CoreSubst
import GHC.Plugins hiding (TcPlugin, msg, (<>))
import GHC.Types.Unique (getKey)

{- Note [Read-only Core Horn pass via liquid-fixpoint]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This pass runs at the head of installCoreToDos before Phase 0 simplification
inlines refineChc (which carries INLINE [0]). It returns ModGuts unmodified,
preserving retained SourceTable certificates and Core/STG Lint invariants.

For each refineChc @a @p $d targetExpr site:
  1. Enclosing lambda parameters, Valid dictionary preconditions, and enclosing
     MkRefined / Bool branch guards are collected as outer Horn binders.
  2. Every unannotated local recursive binding (including polymorphic AbsBinds
     wrappers monomorphized on demand at call sites) is declared as a
     liquid-fixpoint Horn KVar with the result sort FIRST:
       (var $inv_f (resSort cap1Sort ... param1Sort ...))
     putting the result first matches liquid-fixpoint's WfC convention so
     standard Liquid qualifiers (v >= 0, v >= a, v >= a + b) synthesize
     relational loop invariants directly.
  3. Continuation-passing path exploration emits liquid-fixpoint NNF Horn
     constraints (H.All / H.CAnd / H.Head) solved by Horn.Solve.solve.
  4. On F.Unsafe / F.Crash, compilation aborts via ProgramError before STG
     and native code generation.
-}

-- | Read-only Core pass verifying all @refineChc@ sites via @liquid-fixpoint@.
runCoreChcPass :: RefinedPluginOpts -> ModGuts -> CoreM ModGuts
runCoreChcPass opts guts = do
    let curMod = mg_module guts
    pendingObs <- liftIO (takeChcObligations curMod)
    let sites = collectChcSites opts (mg_binds guts)
    when (null sites && not (null pendingObs)) $
        abortCompilation
            ( "Dependent.Plugin.Refined.CoreChc: "
                ++ show (length pendingObs)
                ++ " LiquidChc obligation(s) recorded in "
                ++ moduleNameString (moduleName curMod)
                ++ ", but no refineChc call site was found in Core."
            )
    when (not (null sites)) $ do
        forM_ sites (verifyChcSite opts curMod)
        when (length sites < length pendingObs) $
            abortCompilation
                ( "Dependent.Plugin.Refined.CoreChc: verified only "
                    ++ show (length sites)
                    ++ " of "
                    ++ show (length pendingObs)
                    ++ " recorded LiquidChc obligation(s) in "
                    ++ moduleNameString (moduleName curMod)
                    ++ "."
                )
    pure guts

abortCompilation :: String -> CoreM a
abortCompilation msg = liftIO (throwGhcExceptionIO (ProgramError msg))

-- ---------------------------------------------------------------------------
-- Top-down Core walker collecting refineChc sites with enclosing context
-- ---------------------------------------------------------------------------

data RawPrecond
    = RawValidType !Type
    | RawEqType !Type !Type
    | RawRefinedPred !Type !F.Expr !Type

data WalkCtx = WalkCtx
    { wcBinderName :: !String
    , wcParams :: ![(Id, F.Symbol, F.Sort)]
    , wcSmtEnv :: !CoreSmtEnv
    , wcBoolGuards :: ![F.Expr]
    , wcRawPreconds :: ![RawPrecond]
    , wcRecBinds :: ![(Id, CoreExpr)]
    }

data ChcSite = ChcSite
    { csEnclosingName :: !String
    , csParams :: ![(Id, F.Symbol, F.Sort)]
    , csSmtEnv :: !CoreSmtEnv
    , csBoolGuards :: ![F.Expr]
    , csRawPreconds :: ![RawPrecond]
    , csRecBinds :: ![(Id, CoreExpr)]
    , csCarrierTy :: !Type
    , csPredTy :: !Type
    , csTargetExpr :: !CoreExpr
    }

collectChcSites :: RefinedPluginOpts -> CoreProgram -> [ChcSite]
collectChcSites opts = concatMap walkTop
  where
    walkTop (NonRec b rhs) = walkExpr opts (initCtx (getOccString b)) rhs
    walkTop (Rec prs) = concat [walkExpr opts (initCtx (getOccString b)) rhs | (b, rhs) <- prs]
    initCtx nm = WalkCtx nm [] emptyCoreSmtEnv [] [] []

walkExpr :: RefinedPluginOpts -> WalkCtx -> CoreExpr -> [ChcSite]
walkExpr opts ctx = \case
    Tick _ e -> walkExpr opts ctx e
    Cast e _ -> walkExpr opts ctx e
    Lam b body -> walkExpr opts (extendCtxWithLam opts ctx b) body
    Let (NonRec b rhs) body ->
        let sitesRhs = walkExpr opts ctx rhs
            ctxBody = case translateCoreExpr opts (wcSmtEnv ctx) rhs of
                Right eRhs -> ctx{wcSmtEnv = extendCoreSmtVar b eRhs (wcSmtEnv ctx)}
                Left _ -> ctx
         in sitesRhs ++ walkExpr opts ctxBody body
    Let (Rec prs) body ->
        let ctx' = ctx{wcRecBinds = wcRecBinds ctx ++ prs}
         in concat [walkExpr opts ctx' r | (_, r) <- prs] ++ walkExpr opts ctx' body
    Case scrut bndr _ alts ->
        walkExpr opts ctx scrut ++ concatMap (walkAlt opts ctx scrut bndr) alts
    e@App{} ->
        case matchRefineChcCall e of
            Just (aTy, pTy, targetExpr) ->
                ChcSite
                    { csEnclosingName = wcBinderName ctx
                    , csParams = wcParams ctx
                    , csSmtEnv = wcSmtEnv ctx
                    , csBoolGuards = wcBoolGuards ctx
                    , csRawPreconds = wcRawPreconds ctx
                    , csRecBinds = wcRecBinds ctx
                    , csCarrierTy = aTy
                    , csPredTy = pTy
                    , csTargetExpr = targetExpr
                    }
                    : walkExpr opts ctx targetExpr
            Nothing ->
                let (hd, args) = collectArgs e
                 in walkExpr opts ctx hd ++ concatMap (walkExpr opts ctx) args
    _ -> []

walkAlt :: RefinedPluginOpts -> WalkCtx -> CoreExpr -> Id -> CoreAlt -> [ChcSite]
walkAlt opts ctx scrut bndr (Alt altCon bndrs rhs) = case altCon of
    DataAlt dc
        | dc == trueDataCon ->
            case translateCoreExpr opts (wcSmtEnv ctx) scrut of
                Right eCond -> walkExpr opts ctx{wcBoolGuards = eCond : wcBoolGuards ctx} rhs
                Left _ -> walkExpr opts ctx rhs
        | dc == falseDataCon ->
            case translateCoreExpr opts (wcSmtEnv ctx) scrut of
                Right eCond -> walkExpr opts ctx{wcBoolGuards = F.PNot eCond : wcBoolGuards ctx} rhs
                Left _ -> walkExpr opts ctx rhs
        | getOccString dc == "MkRefined"
        , (xId : _) <- bndrs
        , Just (_, [aTy, pTy]) <- splitTyConApp_maybe (coreFullView (exprType scrut)) ->
            let ctx1 = bindValueParam opts ctx xId
                xExpr = Map.findWithDefault (F.EVar (paramFixSym xId)) (getKey (getUnique xId)) (wcSmtEnv ctx1)
             in walkExpr opts ctx1{wcRawPreconds = RawRefinedPred aTy xExpr pTy : wcRawPreconds ctx1} rhs
        | dc == intDataCon || getOccString dc `elem` ["IS", "NS"]
        , [xId] <- bndrs ->
            case translateCoreExpr opts (wcSmtEnv ctx) scrut of
                Right eS -> walkExpr opts ctx{wcSmtEnv = extendCoreSmtVar bndr eS (extendCoreSmtVar xId eS (wcSmtEnv ctx))} rhs
                Left _ -> walkExpr opts ctx rhs
    _ -> walkExpr opts ctx rhs

extendCtxWithLam :: RefinedPluginOpts -> WalkCtx -> Var -> WalkCtx
extendCtxWithLam opts ctx b
    | not (isId b) = ctx
    | isDictId b = case classifyPredType (idType b) of
        ClassPred cls [bTy]
            | getOccString cls == "Valid" -> ctx{wcRawPreconds = RawValidType bTy : wcRawPreconds ctx}
        _ -> ctx
    | isCoVar b = case classifyPredType (idType b) of
        EqPred NomEq lhs rhs -> ctx{wcRawPreconds = RawEqType lhs rhs : wcRawPreconds ctx}
        _ -> ctx
    | otherwise = bindValueParam opts ctx b

bindValueParam :: RefinedPluginOpts -> WalkCtx -> Id -> WalkCtx
bindValueParam opts ctx b =
    let sym = paramFixSym b
        ty = idType b
        sort = sortOfType opts ty
        nonNeg = [F.PAtom F.Ge (F.EVar sym) (eInt 0) | isNonNegType ty && sort == F.intSort]
     in ctx
            { wcParams = wcParams ctx ++ [(b, sym, sort)]
            , wcSmtEnv = extendCoreSmtVar b (F.EVar sym) (wcSmtEnv ctx)
            , wcBoolGuards = nonNeg ++ wcBoolGuards ctx
            }

paramFixSym :: Id -> F.Symbol
paramFixSym v = fixSym ("p_" ++ getOccString v ++ "_" ++ show (getKey (getUnique v)))

matchRefineChcCall :: CoreExpr -> Maybe (Type, Type, CoreExpr)
matchRefineChcCall expr = case collectArgs expr of
    (Var v, Type aTy : Type pTy : _dict : targetExpr : _)
        | isRefineChcId v -> Just (aTy, pTy, targetExpr)
    _ -> Nothing

isRefineChcId :: Id -> Bool
isRefineChcId v =
    getOccString (idName v) == "refineChc"
        && maybe False ((== "Dependent.Refined.Primitives") . moduleNameString . moduleName) (nameModule_maybe (idName v))

-- ---------------------------------------------------------------------------
-- liquid-fixpoint NNF Horn query generation and solving
-- ---------------------------------------------------------------------------

data RecFnInfo = RecFnInfo
    { rfiId :: !Id
    , rfiKVarName :: !F.Symbol
    , rfiCaptured :: ![(Id, F.Symbol, F.Sort)]
    , rfiParams :: ![(Id, F.Symbol, F.Sort)]
    , rfiResSort :: !F.Sort
    , rfiBody :: !CoreExpr
    }

data PolyRecWrapper = PolyRecWrapper
    { prwTyVars :: ![TyVar]
    , prwInnerRecs :: ![(Id, CoreExpr)]
    , prwTargetId :: !Id
    }

data RecEnv = RecEnv
    { reMono :: !(Map Word64 RecFnInfo)
    , rePoly :: !(Map Word64 PolyRecWrapper)
    }

data HornBuildState = HornBuildState
    { hbsKVars :: ![H.TagVar]
    , hbsCstrs :: ![H.Cstr H.Tag]
    , hbsFresh :: !Int
    , hbsEmittedRec :: !(Set Word64)
    }

emptyHornBuildState :: HornBuildState
emptyHornBuildState = HornBuildState [] [] 0 Set.empty

freshHornSym :: String -> HornBuildState -> (F.Symbol, HornBuildState)
freshHornSym base st =
    let n = hbsFresh st
     in (fixSym (base ++ "_" ++ show n), st{hbsFresh = n + 1})

{- | Wrap universally quantified binders around hypotheses and a head predicate
to form a well-formed @liquid-fixpoint@ NNF Horn constraint.
-}
mkHornClause :: [(F.Symbol, F.Sort, [H.Pred])] -> H.Pred -> String -> H.Cstr H.Tag
mkHornClause [] hd label =
    H.All (H.Bind (fixSym "unit") F.intSort (H.Reft F.PTrue) H.NoTag) (H.Head hd (H.Tag label))
mkHornClause [(sym, sort, ps)] hd label =
    H.All (H.Bind sym sort (mkPredAnd ps) H.NoTag) (H.Head hd (H.Tag label))
mkHornClause ((sym, sort, ps) : rest) hd label =
    H.All (H.Bind sym sort (mkPredAnd ps) H.NoTag) (mkHornClause rest hd label)

mkPredAnd :: [H.Pred] -> H.Pred
mkPredAnd [] = H.Reft F.PTrue
mkPredAnd [p] = p
mkPredAnd ps = H.PAnd ps

addHornCstr :: H.Cstr H.Tag -> HornBuildState -> HornBuildState
addHornCstr c st = st{hbsCstrs = c : hbsCstrs st}

verifyChcSite :: RefinedPluginOpts -> Module -> ChcSite -> CoreM ()
verifyChcSite opts curMod site = do
    let initVarMap = Map.fromList [(getKey (getUnique v), (F.EVar sym, sort)) | (v, sym, sort) <- csParams site]
        transSt0 = emptyTransState{tsVarMap = initVarMap}
        transEnv = TransEnv{teOpts = opts, teLookupFunId = \_ -> pure Nothing, teValidCls = Nothing}
        resSort = sortOfType opts (csCarrierTy site)
        resSym = fixSym "chc_res"
    predRes <- liftIO $ runTransM transEnv transSt0 $ do
        preExprs <- catMaybes <$> mapM (translateRawPrecond (optPleDepth opts)) (csRawPreconds site)
        postExpr <- translatePredApp (optPleDepth opts) (csCarrierTy site) (F.EVar resSym) (csPredTy site)
        pure (preExprs, postExpr)
    (extraPre, postExpr) <- case predRes of
        Left err ->
            abortCompilation
                ( "Dependent.Plugin.Refined.CoreChc ("
                    ++ csEnclosingName site
                    ++ "): failed to translate refinement predicate: "
                    ++ err
                )
        Right (pair, _) -> pure pair

    let allPreconds = map H.Reft (reverse (csBoolGuards site) ++ extraPre)
        outerBinders = attachPreconds allPreconds [(sym, sort) | (_, sym, sort) <- csParams site]
    stFinal <- case buildSiteHorn opts (csEnclosingName site) (csParams site) (csSmtEnv site) (csRecBinds site) outerBinders resSym resSort postExpr (csTargetExpr site) of
        Left err ->
            abortCompilation
                ( "Dependent.Plugin.Refined.CoreChc ("
                    ++ csEnclosingName site
                    ++ "): unsupported Core in Horn generation: "
                    ++ err
                )
        Right st -> pure st

    let query =
            H.Query
                { H.qQuals = defaultIntQualifiers
                , H.qVars = reverse (hbsKVars stFinal)
                , H.qCstr = wrapTopCstr (reverse (hbsCstrs stFinal))
                , H.qCon = HM.empty
                , H.qDis = HM.empty
                , H.qEqns = []
                , H.qDefs = []
                , H.qMats = []
                , H.qData = []
                , H.qOpts = []
                , H.qNums = []
                , H.qKuts = []
                }
    when (optTrace opts)
        $ liftIO
        $ hPutStrLn stderr
        $ "[Refined.CoreChc] "
            ++ moduleNameString (moduleName curMod)
            ++ "."
            ++ csEnclosingName site
            ++ " liquid-fixpoint Horn query:\n"
            ++ F.showpp query
    chcRes <- liftIO (solveHornFixpoint opts query)
    case chcRes of
        ChcSafe sol ->
            when (optTrace opts)
                $ liftIO
                $ hPutStrLn stderr
                $ "[Refined.CoreChc] SAFE ("
                    ++ csEnclosingName site
                    ++ "). liquid-fixpoint inferred KVar solution:\n"
                    ++ sol
        ChcUnsafe detail ->
            abortCompilation
                ( "Refinement Horn verification failed in "
                    ++ moduleNameString (moduleName curMod)
                    ++ "."
                    ++ csEnclosingName site
                    ++ " for goal "
                    ++ showSDocUnsafe (ppr (csCarrierTy site) <+> text ":|" <+> ppr (csPredTy site))
                    ++ "\n  liquid-fixpoint refuted the safety constraint (UNSAFE)."
                    ++ (if null detail then "" else " [" ++ detail ++ "]")
                )
        ChcUnknown reason ->
            abortCompilation ("Refinement Horn verification inconclusive in " ++ csEnclosingName site ++ ": " ++ reason)
        ChcError err ->
            abortCompilation ("Refinement Horn solver error in " ++ csEnclosingName site ++ ": " ++ err)

wrapTopCstr :: [H.Cstr H.Tag] -> H.Cstr H.Tag
wrapTopCstr [c] | H.okCstr c = c
wrapTopCstr cs =
    H.All (H.Bind (fixSym "top") F.intSort (H.Reft F.PTrue) H.NoTag) (H.CAnd cs)

attachPreconds :: [H.Pred] -> [(F.Symbol, F.Sort)] -> [(F.Symbol, F.Sort, [H.Pred])]
attachPreconds pre [] = [(fixSym "env", F.intSort, pre)]
attachPreconds pre [(sym, sort)] = [(sym, sort, pre)]
attachPreconds pre ((sym, sort) : rest) = (sym, sort, []) : attachPreconds pre rest

translateRawPrecond :: Int -> RawPrecond -> TransM (Maybe F.Expr)
translateRawPrecond fuel = \case
    RawValidType bTy -> Just <$> translateType fuel bTy
    RawRefinedPred aTy xExpr pTy -> Just <$> translatePredApp fuel aTy xExpr pTy
    RawEqType lhs0 rhs0 -> do
        let lhs = coreFullView lhs0
            rhs = coreFullView rhs0
        if isPromBool True rhs
            then Just <$> translateType fuel lhs
            else
                if isPromBool False rhs
                    then Just . F.PNot <$> translateType fuel lhs
                    else
                        if isPromBool True lhs
                            then Just <$> translateType fuel rhs
                            else
                                if isPromBool False lhs
                                    then Just . F.PNot <$> translateType fuel rhs
                                    else do
                                        el <- translateType fuel lhs
                                        er <- translateType fuel rhs
                                        pure (Just (F.PAtom F.Eq el er))
  where
    isPromBool b ty = case splitTyConApp_maybe ty of
        Just (tc, []) -> if b then tc == promotedTrueDataCon else tc == promotedFalseDataCon
        _ -> False

-- ---------------------------------------------------------------------------
-- CPS Horn constraint builder (tail recursion, non-tail recursion, AbsBinds)
-- ---------------------------------------------------------------------------

buildSiteHorn ::
    RefinedPluginOpts ->
    String ->
    [(Id, F.Symbol, F.Sort)] ->
    CoreSmtEnv ->
    [(Id, CoreExpr)] ->
    [(F.Symbol, F.Sort, [H.Pred])] ->
    F.Symbol ->
    F.Sort ->
    F.Expr ->
    CoreExpr ->
    Either String HornBuildState
buildSiteHorn opts siteName outerParams smtEnv0 recBinds0 outerBinders resSym resSort postExpr targetExpr = do
    (recEnv0, st1) <- registerRecGroup opts outerParams (RecEnv Map.empty Map.empty) recBinds0 emptyHornBuildState
    (_, st2) <-
        emitExprHorn opts outerParams smtEnv0 recEnv0 outerBinders targetExpr st1 $
            \valExpr bindersFinal stNow ->
                let resBind = (resSym, resSort, [H.Reft (F.PAtom F.Eq (F.EVar resSym) valExpr)])
                    cstr = mkHornClause (bindersFinal ++ [resBind]) (H.Reft postExpr) siteName
                 in Right ((), addHornCstr cstr stNow)
    Right st2

matchPolyRecWrapper :: CoreExpr -> Maybe PolyRecWrapper
matchPolyRecWrapper rhs =
    let (allBndrs, body) = stripDictLetsAndCollectBinders rhs
        tyVars = filter isTyVar allBndrs
        valBndrs = filter (\b -> isId b && not (isDictId b) && not (isCoVar b) && not (isDictLikeId b)) allBndrs
     in case (null valBndrs, stripTicksAndDictLets body) of
            (True, Let (Rec innerPrs) (Var targetId))
                | any (\(i, _) -> i == targetId) innerPrs ->
                    Just (PolyRecWrapper tyVars innerPrs targetId)
            _ -> Nothing
  where
    stripTicksAndDictLets = \case
        Tick _ e -> stripTicksAndDictLets e
        Cast e _ -> stripTicksAndDictLets e
        Let (NonRec b _) e | isDictId b || isCoVar b || isDictLikeId b -> stripTicksAndDictLets e
        other -> other

registerRecGroup ::
    RefinedPluginOpts ->
    [(Id, F.Symbol, F.Sort)] ->
    RecEnv ->
    [(Id, CoreExpr)] ->
    HornBuildState ->
    Either String (RecEnv, HornBuildState)
registerRecGroup opts outerParams existingEnv prs st0 = do
    let groupIds = mkVarSet (map fst prs)
        (polyEntries, monoEntries) = partitionWrappers prs
        polyMap' = foldl' (\m (fnId, pw) -> Map.insert (getKey (getUnique fnId)) pw m) (rePoly existingEnv) polyEntries
    (infos, st1) <- foldM (allocOne groupIds) ([], st0) monoEntries
    let monoMap' = foldl' (\m info -> Map.insert (getKey (getUnique (rfiId info))) info m) (reMono existingEnv) infos
        recEnv' = RecEnv monoMap' polyMap'
    st2 <- foldM (emitRecDef opts recEnv') st1 infos
    Right (recEnv', st2)
  where
    partitionWrappers [] = ([], [])
    partitionWrappers ((fnId, rhs) : rest) =
        let (ps, ms) = partitionWrappers rest
         in case matchPolyRecWrapper rhs of
                Just pw -> ((fnId, pw) : ps, ms)
                Nothing -> (ps, (fnId, rhs) : ms)

    allocOne groupIds (acc, st) (fnId, rhs) =
        let fnKey = getKey (getUnique fnId)
         in if Set.member fnKey (hbsEmittedRec st)
                then Right (acc, st)
                else
                    let (allBndrs, body) = stripDictLetsAndCollectBinders rhs
                        valBndrs = filter (\b -> isId b && not (isDictId b) && not (isCoVar b) && not (isDictLikeId b)) allBndrs
                        paramInfos =
                            [ (b, fixSym ("a_" ++ getOccString b ++ "_" ++ show (getKey (getUnique b))), sortOfType opts (idType b))
                            | b <- valBndrs
                            ]
                        fvs = exprFreeVars rhs
                        captured =
                            [ (v, sym, sort)
                            | (v, sym, sort) <- outerParams
                            , v `elemVarSet` fvs
                            , not (v `elemVarSet` groupIds)
                            ]
                        resSort = sortOfType opts (exprType body)
                        kvName = fixSym ("k_" ++ getOccString fnId ++ "_" ++ show fnKey)
                        -- Result sort FIRST so liquid-fixpoint WfC binds it as the value variable v!
                        argSorts = resSort : map (\(_, _, s) -> s) captured ++ map (\(_, _, s) -> s) paramInfos
                        info = RecFnInfo fnId kvName captured paramInfos resSort body
                        st' =
                            st
                                { hbsKVars = H.HVar kvName argSorts H.NoTag : hbsKVars st
                                , hbsEmittedRec = Set.insert fnKey (hbsEmittedRec st)
                                }
                     in Right (info : acc, st')

    emitRecDef opts' recEnv st info = do
        let capEnv = [(v, F.EVar sym) | (v, sym, _) <- rfiCaptured info]
            parEnv = [(v, F.EVar sym) | (v, sym, _) <- rfiParams info]
            smtEnv = foldl' (\m (v, e) -> extendCoreSmtVar v e m) emptyCoreSmtEnv (capEnv ++ parEnv)
            allParams = rfiCaptured info ++ rfiParams info
            paramBinders =
                [ ( sym
                  , sort
                  , [H.Reft (F.PAtom F.Ge (F.EVar sym) (eInt 0)) | isNonNegType (idType v) && sort == F.intSort]
                  )
                | (v, sym, sort) <- allParams
                ]
        (_, st') <-
            emitExprHorn opts' allParams smtEnv recEnv paramBinders (rfiBody info) st $
                \resExpr bindersFinal stNow ->
                    let (vRes, st1) = freshHornSym "v_res" stNow
                        resBind = (vRes, rfiResSort info, [H.Reft (F.PAtom F.Eq (F.EVar vRes) resExpr)])
                        headArgs = F.EVar vRes : [F.EVar sym | (_, sym, _) <- allParams]
                        cstr = mkHornClause (bindersFinal ++ [resBind]) (H.Var (rfiKVarName info) headArgs) (getOccString (rfiId info))
                     in Right ((), addHornCstr cstr st1)
        Right st'

    foldM _ z [] = Right z
    foldM f z (x : xs) = f z x >>= \z' -> foldM f z' xs

type HornCont =
    F.Expr -> [(F.Symbol, F.Sort, [H.Pred])] -> HornBuildState -> Either String ((), HornBuildState)

addGuardToBinders :: H.Pred -> [(F.Symbol, F.Sort, [H.Pred])] -> [(F.Symbol, F.Sort, [H.Pred])]
addGuardToBinders g [] = [(fixSym "g", F.intSort, [g])]
addGuardToBinders g [(sym, sort, ps)] = [(sym, sort, ps ++ [g])]
addGuardToBinders g (b : bs) = b : addGuardToBinders g bs

emitExprHorn ::
    RefinedPluginOpts ->
    [(Id, F.Symbol, F.Sort)] ->
    CoreSmtEnv ->
    RecEnv ->
    [(F.Symbol, F.Sort, [H.Pred])] ->
    CoreExpr ->
    HornBuildState ->
    HornCont ->
    Either String ((), HornBuildState)
emitExprHorn opts scopeParams smtEnv recEnv binders expr st cont = case expr of
    Tick _ e -> emitExprHorn opts scopeParams smtEnv recEnv binders e st cont
    Cast e _ -> emitExprHorn opts scopeParams smtEnv recEnv binders e st cont
    Lit lit -> translateCoreLit opts lit >>= \e -> cont e binders st
    Var v ->
        case Map.lookup (getKey (getUnique v)) (reMono recEnv) of
            Just info | null (rfiParams info) -> emitRecCall info [] binders st cont
            _ -> case Map.lookup (getKey (getUnique v)) smtEnv of
                Just e -> cont e binders st
                Nothing -> translateCoreExpr opts smtEnv expr >>= \e -> cont e binders st
    Let (NonRec b rhs) body
        | isDictId b || isCoVar b || isDictLikeId b ->
            emitExprHorn opts scopeParams smtEnv recEnv binders body st cont
        | otherwise ->
            emitExprHorn opts scopeParams smtEnv recEnv binders rhs st $ \eRhs bs1 st1 ->
                emitExprHorn opts scopeParams (extendCoreSmtVar b eRhs smtEnv) recEnv bs1 body st1 cont
    Let (Rec prs) body -> do
        (recEnv', st1) <- registerRecGroup opts scopeParams recEnv prs st
        emitExprHorn opts scopeParams smtEnv recEnv' binders body st1 cont
    Case scrut bndr _ alts ->
        emitCaseHorn opts scopeParams smtEnv recEnv binders scrut bndr alts st cont
    e@App{} ->
        let (hd, allArgs) = collectArgs e
            typeArgs = [t | Type t <- allArgs]
            valArgs = filter isValueCoreArg allArgs
         in case hd of
                Var v
                    | Just pw <- Map.lookup (getKey (getUnique v)) (rePoly recEnv) -> do
                        let innerRecExpr = Let (Rec (prwInnerRecs pw)) (Var (prwTargetId pw))
                            sub0 = CoreSubst.mkEmptySubst (mkInScopeSet (exprFreeVars innerRecExpr `unionVarSet` mkVarSet (prwTyVars pw)))
                            sub = foldl' (\s (tv, ty) -> CoreSubst.extendTvSubst s tv ty) sub0 (zip (prwTyVars pw) typeArgs)
                        case CoreSubst.substExpr sub innerRecExpr of
                            Let (Rec specPrs) (Var specTarget) -> do
                                (recEnv', st1) <- registerRecGroup opts scopeParams recEnv specPrs st
                                case Map.lookup (getKey (getUnique specTarget)) (reMono recEnv') of
                                    Just info | length valArgs == length (rfiParams info) ->
                                        emitArgsHorn opts scopeParams smtEnv recEnv' binders valArgs st1 $ \argExprs bs1 st2 ->
                                            emitRecCall info argExprs bs1 st2 cont
                                    _ -> Left ("Specialized recursive wrapper arity mismatch for " ++ getOccString v)
                            _ -> Left ("Unexpected specialized wrapper form for " ++ getOccString v)
                    | Just info <- Map.lookup (getKey (getUnique v)) (reMono recEnv)
                    , length valArgs == length (rfiParams info) ->
                        emitArgsHorn opts scopeParams smtEnv recEnv binders valArgs st $ \argExprs bs1 st1 ->
                            emitRecCall info argExprs bs1 st1 cont
                    | getOccString v `elem` ["IS", "NS"]
                    , [arg] <- valArgs ->
                        case arg of
                            Lit (LitNumber _ n) -> cont (eInt n) binders st
                            _ -> emitExprHorn opts scopeParams smtEnv recEnv binders arg st cont
                    | getOccString v == "I#"
                    , [arg] <- valArgs ->
                        emitExprHorn opts scopeParams smtEnv recEnv binders arg st $ \ea bs1 st1 ->
                            let eFinal = case (optIntMode opts, ea) of
                                    (IntBitVec64, F.ECon (F.I n)) -> eBv64 n
                                    _ -> ea
                             in cont eFinal bs1 st1
                    | Just dc <- isDataConWorkId_maybe v
                    , Just (_, succDc) <- isPeanoNatTyCon (dataConTyCon dc)
                    , dc == succDc
                    , [arg] <- valArgs ->
                        emitExprHorn opts scopeParams smtEnv recEnv binders arg st $ \ea bs1 st1 ->
                            cont (F.EBin F.Plus (eInt 1) ea) bs1 st1
                    | [a] <- valArgs ->
                        emitExprHorn opts scopeParams smtEnv recEnv binders a st $ \ea bs1 st1 ->
                            translateCoreUnaryOp opts v ea >>= \r -> cont r bs1 st1
                    | [a, b] <- valArgs ->
                        let isIntArg = isFixedIntType (exprType a)
                         in emitExprHorn opts scopeParams smtEnv recEnv binders a st $ \ea bs1 st1 ->
                                emitExprHorn opts scopeParams smtEnv recEnv bs1 b st1 $ \eb bs2 st2 ->
                                    translateCoreBinOp opts isIntArg v ea eb >>= \r -> cont r bs2 st2
                _ -> translateCoreExpr opts smtEnv e >>= \smtE -> cont smtE binders st
    other -> Left ("Unsupported Core expression in Horn verification: " ++ showSDocUnsafe (ppr other))
  where
    -- ANF-bind each non-trivial argument expression before applying the KVar so
    -- liquid-fixpoint qualifier instantiation sees pure variables.
    emitRecCall info argExprs bs1 st1 k =
        let (argBinds, argSyms, st2) = anfArgs (map (\(_, _, s) -> s) (rfiParams info)) argExprs st1
            (rSym, st3) = freshHornSym "r" st2
            capArgs = [F.EVar sym | (_, sym, _) <- rfiCaptured info]
            callPred = H.Var (rfiKVarName info) (F.EVar rSym : capArgs ++ map F.EVar argSyms)
            resBind = (rSym, rfiResSort info, [callPred])
         in k (F.EVar rSym) (bs1 ++ argBinds ++ [resBind]) st3

    anfArgs [] [] s = ([], [], s)
    anfArgs (srt : srts) (ae : aes) s =
        let (aSym, s1) = freshHornSym "arg" s
            (bsRest, symsRest, s2) = anfArgs srts aes s1
            b = (aSym, srt, [H.Reft (F.PAtom F.Eq (F.EVar aSym) ae)])
         in (b : bsRest, aSym : symsRest, s2)
    anfArgs _ _ s = ([], [], s)

emitArgsHorn ::
    RefinedPluginOpts ->
    [(Id, F.Symbol, F.Sort)] ->
    CoreSmtEnv ->
    RecEnv ->
    [(F.Symbol, F.Sort, [H.Pred])] ->
    [CoreExpr] ->
    HornBuildState ->
    ([F.Expr] -> [(F.Symbol, F.Sort, [H.Pred])] -> HornBuildState -> Either String ((), HornBuildState)) ->
    Either String ((), HornBuildState)
emitArgsHorn _ _ _ _ bs [] st cont = cont [] bs st
emitArgsHorn opts sp env recEnv bs (a : as) st cont =
    emitExprHorn opts sp env recEnv bs a st $ \ea bs1 st1 ->
        emitArgsHorn opts sp env recEnv bs1 as st1 $ \eas bs2 st2 ->
            cont (ea : eas) bs2 st2

emitCaseHorn ::
    RefinedPluginOpts ->
    [(Id, F.Symbol, F.Sort)] ->
    CoreSmtEnv ->
    RecEnv ->
    [(F.Symbol, F.Sort, [H.Pred])] ->
    CoreExpr ->
    Id ->
    [CoreAlt] ->
    HornBuildState ->
    HornCont ->
    Either String ((), HornBuildState)
emitCaseHorn opts sp env recEnv binders scrut bndr alts st cont =
    emitExprHorn opts sp env recEnv binders scrut st $ \eScrut bs1 st1 -> case alts of
        [Alt (DataAlt dc) [x] rhs]
            | dc == intDataCon || getOccString dc `elem` ["IS", "NS"] ->
                emitExprHorn opts sp (extendCoreSmtVar bndr eScrut (extendCoreSmtVar x eScrut env)) recEnv bs1 rhs st1 cont
        [Alt DEFAULT [] rhs] ->
            emitExprHorn opts sp (extendCoreSmtVar bndr eScrut env) recEnv bs1 rhs st1 cont
        [Alt (DataAlt dc1) [] rhs1, Alt (DataAlt dc2) [] rhs2]
            | (dc1 == falseDataCon && dc2 == trueDataCon) || (dc1 == trueDataCon && dc2 == falseDataCon) -> do
                let (tRhs, fRhs) = if dc1 == trueDataCon then (rhs1, rhs2) else (rhs2, rhs1)
                (_, st2) <- emitExprHorn opts sp env recEnv (addGuardToBinders (H.Reft eScrut) bs1) tRhs st1 cont
                emitExprHorn opts sp env recEnv (addGuardToBinders (H.Reft (F.PNot eScrut)) bs1) fRhs st2 cont
        [Alt DEFAULT [] defRhs, Alt (DataAlt dc) [] brRhs]
            | dc == trueDataCon || dc == falseDataCon -> do
                let (tRhs, fRhs) = if dc == trueDataCon then (brRhs, defRhs) else (defRhs, brRhs)
                (_, st2) <- emitExprHorn opts sp env recEnv (addGuardToBinders (H.Reft eScrut) bs1) tRhs st1 cont
                emitExprHorn opts sp env recEnv (addGuardToBinders (H.Reft (F.PNot eScrut)) bs1) fRhs st2 cont
        [Alt DEFAULT [] defRhs, Alt (LitAlt (LitNumber _ 1)) [] oneRhs] -> do
            (_, st2) <- emitExprHorn opts sp env recEnv (addGuardToBinders (H.Reft eScrut) bs1) oneRhs st1 cont
            emitExprHorn opts sp env recEnv (addGuardToBinders (H.Reft (F.PNot eScrut)) bs1) defRhs st2 cont
        [Alt DEFAULT [] defRhs, Alt (LitAlt (LitNumber _ 0)) [] zeroRhs] -> do
            (_, st2) <- emitExprHorn opts sp env recEnv (addGuardToBinders (H.Reft eScrut) bs1) defRhs st1 cont
            emitExprHorn opts sp env recEnv (addGuardToBinders (H.Reft (F.PNot eScrut)) bs1) zeroRhs st2 cont
        [Alt (DataAlt dc1) [x1] r1, Alt (DataAlt dc2) [x2] r2, Alt (DataAlt dc3) [x3] r3]
            | map getOccString [dc1, dc2, dc3] == ["IS", "IP", "IN"] ->
                let env1 = extendCoreSmtVar bndr eScrut (extendCoreSmtVar x1 eScrut env)
                    env2 = extendCoreSmtVar bndr eScrut (extendCoreSmtVar x2 eScrut env)
                    env3 = extendCoreSmtVar bndr eScrut (extendCoreSmtVar x3 eScrut env)
                 in case emitExprHorn opts{optIntMode = IntUnbounded} sp env1 recEnv bs1 r1 st1 cont of
                        Right ok -> Right ok
                        Left _ -> do
                            (_, st2) <- emitExprHorn opts sp env2 recEnv (addGuardToBinders (H.Reft (F.PAtom F.Ge eScrut (eInt 0))) bs1) r2 st1 cont
                            emitExprHorn opts sp env3 recEnv (addGuardToBinders (H.Reft (F.PAtom F.Lt eScrut (eInt 0))) bs1) r3 st2 cont
        [Alt (DataAlt dc1) bsA rhs1, Alt (DataAlt dc2) bsB rhs2]
            | Just (zeroDc, succDc) <- isPeanoNatTyCon (dataConTyCon dc1) -> do
                let (zRhs, sBndrs, sRhs) =
                        if dc1 == zeroDc && dc2 == succDc
                            then (rhs1, bsB, rhs2)
                            else (rhs2, bsA, rhs1)
                (_, st2) <- emitExprHorn opts sp env recEnv (addGuardToBinders (H.Reft (F.PAtom F.Eq eScrut (eInt 0))) bs1) zRhs st1 cont
                case sBndrs of
                    [m] ->
                        let envS = extendCoreSmtVar m (F.EBin F.Minus eScrut (eInt 1)) env
                         in emitExprHorn opts sp envS recEnv (addGuardToBinders (H.Reft (F.PAtom F.Gt eScrut (eInt 0))) bs1) sRhs st2 cont
                    _ -> Left "Unexpected Peano S binder arity in Core Horn case"
        _ -> Left ("Unsupported Core case in Horn generation: " ++ showSDocUnsafe (ppr (Case scrut bndr (exprType scrut) alts)))

isValueCoreArg :: CoreExpr -> Bool
isValueCoreArg (Type _) = False
isValueCoreArg (Coercion _) = False
isValueCoreArg (Var v) | isDictId v = False
isValueCoreArg a = not (isDictType (exprType a))

isDictLikeId :: Id -> Bool
isDictLikeId v = isDictType (idType v)

stripDictLetsAndCollectBinders :: CoreExpr -> ([Var], CoreExpr)
stripDictLetsAndCollectBinders = go []
  where
    go acc = \case
        Tick _ e -> go acc e
        Cast e _ -> go acc e
        Lam b body -> go (b : acc) body
        Let (NonRec b _) body | isDictId b || isCoVar b || isDictLikeId b -> go acc body
        other -> (reverse acc, other)

isDictType :: Type -> Bool
isDictType ty = case splitTyConApp_maybe (coreFullView ty) of
    Just (tc, _) -> isClassTyCon tc
    Nothing -> False
