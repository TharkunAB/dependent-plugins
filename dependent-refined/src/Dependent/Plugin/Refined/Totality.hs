{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

{- |
Module      : Dependent.Plugin.Refined.Totality
Description : liquid-fixpoint backed termination measure and refinement-totality analyzer
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

GHC's @totalityCheckPlugin@ hook checks rankings for supported Integer
and algebraic datatype bindings. The standalone checker uses
@liquid-fixpoint@ and Z3 for:

1. Well-founded numeric and lexicographic ranking measures for non-structural
   recursion (countdown loops, Euclidean @gcd@, repeated subtraction @divMod@).
2. Unreachability of partial operations (@div@/@mod@ with a refined non-zero
   divisor, or impossible @error@/@patError@ branches ruled out by @Valid@
   preconditions and branch guards).
-}
module Dependent.Plugin.Refined.Totality (
    -- * Three-way totality verdict (mirrors GHC totalityCheckPlugin)
    RefinedTotalityResult (..),

    -- * Core-level entry point
    checkCoreBindingTotality,
    refinedTotalityCheckPlugin,

    -- * Direct Fixpoint verification entry points
    RecStep (..),
    checkMeasureDescent,
    checkPartialReachability,
) where

import Data.List (intercalate)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)

import Dependent.Plugin.Refined.NumericRank (numberLiteral)
import Dependent.Plugin.Refined.Ranking (proveRankingScc)
import Dependent.Plugin.Refined.Smt (
    RefinedPluginOpts (..),
    SmtResult (..),
    checkValidityFixpoint,
    eInt,
    fixSym,
 )
import Dependent.Plugin.Refined.Translate (
    CoreSmtEnv,
    TransEnv (..),
    TransState (..),
    emptyCoreSmtEnv,
    emptyTransState,
    extendCoreSmtVar,
    isNonNegType,
    runTransM,
    sortOfType,
    translateCoreExpr,
    translateType,
 )

import Language.Fixpoint.Types qualified as F

import GHC.Builtin.Modules (gHC_INTERNAL_NUM_INTEGER)
import GHC.Core.Predicate (Pred (ClassPred), classifyPredType, isDictId)
import GHC.Core.Rules.Trust (ruleReach, trustedClosedRule)
import GHC.Core.SimpleOpt (SimpleOpts (so_eta_red), simpleOptExpr)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Data.Bag (bagToList)
import GHC.Data.OrdList (fromOL)
import GHC.Driver.Config (initSimpleOpts)
import GHC.Hs.Utils (CollectFlag (CollNoDictBinders), collectHsBindBinders)
import GHC.HsToCore.Binds (dsTopLHsBinds)
import GHC.HsToCore.Monad (initDs)
import GHC.Plugins hiding (TcPlugin, msg, (<>))
import GHC.Tc.Gen.SourceTable (sourceRuleOwners, unfoldingTemplateOrDFun)
import GHC.Tc.Types (TcGblEnv (..), tcVisibleOrphanMods)
import GHC.Tc.Types.Evidence (EvBind (..), EvTerm (EvExpr))
import GHC.Types.Error (errorsFound)
import GHC.Types.Unique (getKey)
import GHC.Unit.External (ExternalPackageState (eps_rule_base))

{- Note [Three-way totality verdict for totalityCheckPlugin]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
RefinedTotalityResult matches GHC's three-way totality plugin protocol:

  * RefinedTotal reason     -> TotalityPluginTotal "Dependent.Plugin.Refined"
  * RefinedNotTotal details -> TotalityPluginNotTotal "Dependent.Plugin.Refined" (text details)
  * RefinedUnknown reason   -> TotalityPluginUnknown
-}

-- | Result of the standalone arithmetic termination and partiality checks.
data RefinedTotalityResult
    = -- | Proven total with a human-readable justification.
      RefinedTotal !String
    | {- | Refuted with a Z3 counterexample witnessing a reachable partial
      failure or non-decreasing recursive step.
      -}
      RefinedNotTotal !String
    | -- | Outside the supported SMT fragment or solver returned @unknown@.
      RefinedUnknown !String
    deriving (Eq, Show)

{- | Run the ranking checkers on a supported recursive SCC.

GHC has already checked coverage. Verify the complete Core fragment before
using the arithmetic translation as a totality certificate. The translation
also serves the standalone analysis, which can inspect individual expressions.
-}
refinedTotalityCheckPlugin :: RefinedPluginOpts -> TotalityCheckPlugin
refinedTotalityCheckPlugin opts =
    TotalityCheckPlugin
        { totalityPluginInit = \_ -> pure ()
        , totalityPluginCheck = \() ctx bindings -> case bindings of
            [binding]
                | tbUserBinding binding
                , eligible ctx
                , let fn = tbId binding
                      rhs = tbExpr binding
                      (params, body) = collectBinders rhs
                , not (null params)
                , all (\v -> isId v && varType v `eqType` integerTy) params
                , not (null (exprSomeFreeVarsList (== fn) rhs))
                , supportedRankingBody fn params (mkVarSet params) body -> do
                    rewritten <- hasUntrustedRules ctx fn rhs
                    if rewritten
                        then pure TotalityPluginUnknown
                        else do
                            result <- checkCoreBindingTotality opts fn rhs
                            pure $ case result of
                                RefinedTotal _ -> TotalityPluginTotal provenance
                                RefinedNotTotal reason
                                    | Just _ <- selfCallArgs fn params body ->
                                        TotalityPluginNotTotal provenance (text reason)
                                _ -> TotalityPluginUnknown
            _
                | eligible ctx -> do
                    let rulesSafe = not <$> anyM (\b -> hasUntrustedRules ctx (tbId b) (tbExpr b)) bindings
                        expand = expandDictionaries (dictionaryAliases ctx)
                        ranked = [b{tbExpr = expand (tbExpr b)} | b <- bindings]
                        platform = targetPlatform (hsc_dflags (tcc_hsc_env ctx))
                    proved <- case ranked of
                        [b] | closedNumericProof ctx b -> rulesSafe
                        _ -> proveRankingScc opts platform rulesSafe (helperBody ctx) ranked
                    pure (if proved then TotalityPluginTotal provenance else TotalityPluginUnknown)
                | otherwise -> pure TotalityPluginUnknown
        , totalityPluginStop = \() -> pure ()
        }
  where
    provenance = "Dependent.Plugin.Refined"
    eligible ctx = fst (tcc_builtin_reason ctx) `elem` [ReasonNoDecrease, ReasonCallsNotTotal, ReasonTooManyGraphs]
    anyM _ [] = pure False
    anyM f (x : xs) = f x >>= \ok -> if ok then pure True else anyM f xs

-- | Recognize a closed proof that applies a verified function to a defined numeric literal.
closedNumericProof :: TotalityCheckCtx -> TotalityBinding -> Bool
closedNumericProof ctx b
    | tbUserBinding b
    , (Var fn, [arg]) <- collectArgs (tbExpr b)
    , fn /= tbId b
    , Just (_, _, _, input, result) <- splitFunTy_maybe (idType fn)
    , eqType input (exprType arg) && eqType result (idType (tbId b))
    , Just _ <- zeroPayloadProofDataCon_maybe result
    , Just VerdictTotal{} <- tcc_lookup_verdict ctx (idName fn)
    , (Var literal, args) <- collectArgs arg
    , Just _ <- numberLiteral (targetPlatform (hsc_dflags (tcc_hsc_env ctx))) literal args =
        True
    | otherwise = False

-- | Obtain checked Core for an exact, previously verified helper.
helperBody :: TotalityCheckCtx -> Id -> IO (Maybe CoreExpr)
helperBody ctx fn
    | Just VerdictTotal{} <- tcc_lookup_verdict ctx name = do
        candidate <-
            if isLocalId fn || nameModule_maybe name == Just (tcg_semantic_mod tcgEnv)
                then localBody
                else pure stableBody
        case candidate of
            Just rhs | eqType (exprType rhs) (idType fn) -> do
                rewritten <- hasUntrustedRules ctx fn rhs
                pure (if rewritten then Nothing else Just rhs)
            _ -> pure Nothing
    | otherwise = pure Nothing
  where
    name = idName fn
    tcgEnv = tcc_tcg_env ctx
    unfolding = realIdUnfolding fn
    stableBody
        | isStableUserUnfolding unfolding = maybeUnfoldingTemplate unfolding
        | otherwise = Nothing

    -- Re-desugar the exact zonked local binding. Running the module
    -- desugarer here would re-enter the totality plugin.
    localBody = case filter definesHelper (tcg_binds tcgEnv) of
        [binding] -> do
            let hscEnv = hscUpdateFlags (flip gopt_unset Opt_EnableRewriteRules) (tcc_hsc_env ctx)
                opts = (initSimpleOpts (hsc_dflags hscEnv)){so_eta_red = False}
            (diagnostics, core) <- initDs hscEnv tcgEnv (dsTopLHsBinds [binding])
            pure $ case core of
                Just pairs | not (errorsFound diagnostics) ->
                    case [rhs | (v, rhs) <- fromOL pairs, idName v == name] of
                        [rhs] -> Just (simpleOptExpr opts rhs)
                        _ -> Nothing
                _ -> Nothing
        _ -> pure Nothing
    definesHelper = any ((== name) . idName) . collectHsBindBinders CollNoDictBinders . unLoc

{- Note [Dictionaries in ranking expressions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The hook sees one binding at a time. Its overloaded operations can refer
to dictionary aliases from the module evidence. Follow variable aliases
of exactly the same dictionary type. Leave given, computed and cyclic
evidence untouched. The numeric checker still verifies the identity of
the final global dictionary. Rule reachability follows the same aliases.
-}

-- | Collect the module's type-preserving dictionary aliases.
dictionaryAliases :: TotalityCheckCtx -> IdEnv Id
dictionaryAliases ctx =
    mkVarEnv
        [ (v, target)
        | EvBind{eb_lhs = v, eb_rhs = EvExpr (Var target)} <- bagToList (tcg_ev_binds (tcc_tcg_env ctx))
        , isDictId v
        , isId target
        , eqType (idType v) (idType target)
        ]

-- | Replace free aliases only when the evidence chain reaches a global dictionary.
expandDictionaries :: IdEnv Id -> CoreExpr -> CoreExpr
expandDictionaries aliases rhs = case replacements of
    [] -> rhs
    _ -> substExpr (mkOpenSubst inScope replacements) rhs
  where
    originals = filter isLocalId (exprSomeFreeVarsList isDictId rhs)
    replacements = [(v, Var target) | v <- originals, Just target <- [resolve emptyVarSet v]]
    inScope = mkInScopeSet (exprFreeVars rhs `unionVarSet` mkVarSet [v | (_, Var v) <- replacements])
    resolve seen v
        | v `elemVarSet` seen = Nothing
        | isGlobalId v = Just v
        | otherwise = lookupVarEnv aliases v >>= resolve (extendVarSet seen v)

-- | Check local and imported rules before using standard arithmetic semantics.
hasUntrustedRules :: TotalityCheckCtx -> Id -> CoreExpr -> IO Bool
hasUntrustedRules ctx fn rhs = do
    eps <- hscEPS hscEnv
    homeRules <-
        hugRulesBelow
            hscEnv
            (homeUnitId (hsc_home_unit hscEnv))
            (GWIB (moduleName thisModule) NotBoot)
    -- The rules of each module count.
    strippedHeads <- visibleUnloadedSourceRuleHeads hscEnv (\_ _ -> True) False thisModule (tcg_src tcgEnv) orphans
    let ruleEnv =
            emptyRuleEnv
                { re_home_rules = homeRules
                , re_eps_rules = eps_rule_base eps
                , re_visible_orphs = orphans
                }
        sourceHeads = sourceRuleOwners (tcg_rules tcgEnv) `unionNameSet` strippedHeads
        rewritten v =
            idName v `elemNameSet` sourceHeads
                || any (not . trustedClosedRule (hsc_units hscEnv)) (getRules ruleEnv v)
        reachable = ruleReach ruleEnv definition isId [fn]
    pure (any rewritten reachable)
  where
    aliases = dictionaryAliases ctx
    definition v
        | v == fn = Just rhs
        | isLocalId v, isDictId v, Just target <- lookupVarEnv aliases v = Just (Var target)
        | otherwise = unfoldingTemplateOrDFun (realIdUnfolding v)

    hscEnv = tcc_hsc_env ctx
    tcgEnv = tcc_tcg_env ctx
    thisModule = tcg_mod tcgEnv
    orphans = tcVisibleOrphanMods tcgEnv

{- | Check a first-order Integer body, including every arm of a Boolean case.
See Note [Totality hook arithmetic fragment].
-}
supportedRankingBody :: Id -> [Id] -> VarSet -> CoreExpr -> Bool
supportedRankingBody fn params scope expr
    | Just args <- selfCallArgs fn params expr = all (arithmeticValue scope) args
supportedRankingBody fn params scope (Tick _ expr) = supportedRankingBody fn params scope expr
supportedRankingBody fn params scope (Case scrut _ _ alts) =
    arithmeticValue scope scrut
        && case completeBoolAlts alts of
            Just [Alt _ [] first, Alt _ [] second] ->
                supportedRankingBody fn params scope first
                    && supportedRankingBody fn params scope second
            _ -> False
supportedRankingBody _ _ scope expr = arithmeticValue scope expr

-- | Recognize a saturated tail call to the current binding.
selfCallArgs :: Id -> [Id] -> CoreExpr -> Maybe [CoreExpr]
selfCallArgs fn params (Tick _ expr) = selfCallArgs fn params expr
selfCallArgs fn params expr
    | (Var callee, args) <- collectArgs expr
    , callee == fn
    , length args == length params
    , and (zipWith (\arg param -> exprType arg `eqType` varType param) args params) =
        Just args
    | otherwise = Nothing

-- | Return the two exhaustive Boolean alternatives, making DEFAULT explicit.
completeBoolAlts :: [CoreAlt] -> Maybe [CoreAlt]
completeBoolAlts [Alt DEFAULT [] fallback, alternative@(Alt (DataAlt dc) [] _)]
    | dc == trueDataCon = Just [Alt (DataAlt falseDataCon) [] fallback, alternative]
    | dc == falseDataCon = Just [alternative, Alt (DataAlt trueDataCon) [] fallback]
completeBoolAlts alts@[Alt (DataAlt first) [] _, Alt (DataAlt second) [] _]
    | [first, second] == [falseDataCon, trueDataCon] = Just alts
completeBoolAlts _ = Nothing

{- Note [Totality hook arithmetic fragment]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A nominally total result can allow GHC to erase a proof. Keep unsupported
Core out of the arithmetic translator when using it for this purpose.
Accept saturated self calls only at the end of a branch. Check every
Boolean alternative. Admit arithmetic operations by their defining module.
Class selectors use evidence bindings outside this SCC and are unsupported.
Check for rewrite rules on the binding and on functions that the simplifier
can reach through unfoldings and trusted rules.

The ranking checker can find a non-decreasing step without proving
divergence. Publish its refutation only for an unconditional tail call
to the same binding with total arguments. Every execution then recurs.
-}

-- | Validate an Integer expression or terminal constructor.
arithmeticValue :: VarSet -> CoreExpr -> Bool
arithmeticValue scope (Tick _ expr) = arithmeticValue scope expr
arithmeticValue _ (Lit (LitNumber LitNumInt _)) = True
arithmeticValue scope expr
    | (Var v, args) <- collectArgs expr = case args of
        [] | v `elemVarSet` scope -> True
        [arg]
            | isDataConWorkId_maybe v == Just integerISDataCon ->
                arithmeticValue scope arg
        [a, b]
            | known gHC_INTERNAL_NUM_INTEGER ["integerAdd", "integerSub", "integerMul", "integerLt", "integerLe", "integerGt", "integerGe"] v ->
                arithmeticValue scope a && arithmeticValue scope b
        _
            | Just dc <- isDataConId_maybe v
            , dataConSourceArity dc == 0 ->
                all isTyCoArg args
        _ -> False
  where
    known modl occs v =
        isGlobalId v
            && nameModule_maybe (idName v) == Just modl
            && getOccString v `elem` occs
arithmeticValue _ _ = False

-- | A single recursive call step under a set of path guards.
data RecStep = RecStep
    { rsGuards :: ![F.Expr]
    -- ^ Path guards holding when this recursive call executes.
    , rsNextArgs :: ![F.Expr]
    -- ^ Fixpoint expressions for the recursive call's arguments.
    }
    deriving (Eq, Show)

data PartialObligation = PartialObligation
    { poLabel :: !String
    , poGuards :: ![F.Expr]
    , poFailureCond :: !F.Expr
    }

data CandidateMeasure = CandidateMeasure
    { cmName :: !String
    , cmBounded :: !F.Expr
    , cmDescent :: !([F.Expr] -> F.Expr)
    }

{- | Analyze a Core binding @(fnId, rhs)@ for numeric termination measures and
refinement-unreachable partial branches.
-}
checkCoreBindingTotality :: RefinedPluginOpts -> Id -> CoreExpr -> IO RefinedTotalityResult
checkCoreBindingTotality opts fnId rhs = do
    let (allBndrs, body) = collectBinders rhs
        (params, rawValidTys, smtEnv0, nonNegGuards) = collectLamParams opts allBndrs
        initVarMap = Map.fromList [(getKey (getUnique v), (F.EVar sym, sort)) | (v, sym, sort) <- params]
        transSt0 = emptyTransState{tsVarMap = initVarMap}
        transEnv = TransEnv{teOpts = opts, teLookupFunId = \_ -> pure Nothing, teValidCls = Nothing}
    preRes <- runTransM transEnv transSt0 (catMaybes <$> mapM (fmap Just . translateType (optPleDepth opts)) rawValidTys)
    let validGuards = either (const []) fst preRes
        baseGuards = nonNegGuards ++ validGuards
        smtParams = [(sym, sort) | (_, sym, sort) <- params]
    case collectRecAndPartial opts fnId (length params) smtEnv0 [] body of
        Left reason -> pure (RefinedUnknown reason)
        Right (recSteps, partialObs) -> do
            partialRes <- checkAllPartials opts smtParams baseGuards partialObs
            case partialRes of
                RefinedNotTotal msg -> pure (RefinedNotTotal msg)
                RefinedUnknown msg -> pure (RefinedUnknown msg)
                RefinedTotal pMsg ->
                    if null recSteps
                        then pure (RefinedTotal pMsg)
                        else checkMeasureDescent opts smtParams baseGuards recSteps

collectLamParams ::
    RefinedPluginOpts ->
    [Var] ->
    ([(Id, F.Symbol, F.Sort)], [Type], CoreSmtEnv, [F.Expr])
collectLamParams opts = go [] [] emptyCoreSmtEnv []
  where
    go ps vs env nns [] = (reverse ps, reverse vs, env, reverse nns)
    go ps vs env nns (b : bs)
        | not (isId b) = go ps vs env nns bs
        | isDictId b = case classifyPredType (idType b) of
            ClassPred cls [bTy] | getOccString cls == "Valid" -> go ps (bTy : vs) env nns bs
            _ -> go ps vs env nns bs
        | isCoVar b = go ps vs env nns bs
        | otherwise =
            let sym = fixSym ("t_" ++ getOccString b ++ "_" ++ show (getKey (getUnique b)))
                ty = idType b
                sort = sortOfType opts ty
                env' = extendCoreSmtVar b (F.EVar sym) env
                nns' = [F.PAtom F.Ge (F.EVar sym) (eInt 0) | isNonNegType ty && sort == F.intSort] ++ nns
             in go ((b, sym, sort) : ps) vs env' nns' bs

collectRecAndPartial ::
    RefinedPluginOpts ->
    Id ->
    Int ->
    CoreSmtEnv ->
    [F.Expr] ->
    CoreExpr ->
    Either String ([RecStep], [PartialObligation])
collectRecAndPartial opts fnId arity = go
  where
    go env guards = \case
        Tick _ e -> go env guards e
        Cast e _ -> go env guards e
        Lit _ -> Right ([], [])
        Var v
            | isErrorOcc (getOccString v) ->
                Right ([], [PartialObligation (getOccString v) guards F.PTrue])
            | otherwise -> Right ([], [])
        Let (NonRec b rhs) body -> do
            (r1, p1) <- go env guards rhs
            let env' = either (const env) (\e -> extendCoreSmtVar b e env) (translateCoreExpr opts env rhs)
            (r2, p2) <- go env' guards body
            Right (r1 ++ r2, p1 ++ p2)
        Let (Rec prs) body -> do
            parts <- mapM (go env guards . snd) prs
            (rB, pB) <- go env guards body
            Right (concatMap fst parts ++ rB, concatMap snd parts ++ pB)
        Case scrut bndr _ alts -> do
            (rS, pS) <- go env guards scrut
            altParts <- mapM (goAlt env guards scrut bndr) (maybe alts id (completeBoolAlts alts))
            Right (rS ++ concatMap fst altParts, pS ++ concatMap snd altParts)
        e@App{} ->
            let (hd, allArgs) = collectArgs e
                valArgs = filter isValueCoreArg allArgs
             in do
                    argParts <- mapM (go env guards) valArgs
                    let rArgs = concatMap fst argParts
                        pArgs = concatMap snd argParts
                    case hd of
                        Var v
                            | v == fnId
                            , length valArgs == arity -> do
                                nextExprs <- mapM (translateCoreExpr opts env) valArgs
                                Right (RecStep guards nextExprs : rArgs, pArgs)
                            | isDivModOcc (getOccString v)
                            , [_, divisor] <- valArgs -> do
                                dExpr <- translateCoreExpr opts env divisor
                                Right (rArgs, PartialObligation (getOccString v ++ " divisor /= 0") guards (F.PAtom F.Eq dExpr (eInt 0)) : pArgs)
                            | isErrorOcc (getOccString v) ->
                                Right (rArgs, PartialObligation (getOccString v) guards F.PTrue : pArgs)
                        _ -> Right (rArgs, pArgs)
        _ -> Right ([], [])

    goAlt env guards scrut bndr (Alt altCon bndrs rhs) = case altCon of
        DataAlt dc
            | dc == trueDataCon ->
                either (const (go env guards rhs)) (\c -> go env (c : guards) rhs) (translateCoreExpr opts env scrut)
            | dc == falseDataCon ->
                either (const (go env guards rhs)) (\c -> go env (F.PNot c : guards) rhs) (translateCoreExpr opts env scrut)
            | dc == intDataCon || getOccString dc `elem` ["IS", "NS"]
            , [x] <- bndrs ->
                either
                    (const (go env guards rhs))
                    (\eS -> go (extendCoreSmtVar bndr eS (extendCoreSmtVar x eS env)) guards rhs)
                    (translateCoreExpr opts env scrut)
        _ -> go env guards rhs

    isValueCoreArg (Type _) = False
    isValueCoreArg (Coercion _) = False
    isValueCoreArg (Var v) | isDictId v = False
    isValueCoreArg a = case splitTyConApp_maybe (coreFullView (exprType a)) of
        Just (tc, _) -> not (isClassTyCon tc)
        Nothing -> True

    isDivModOcc occ = occ `elem` ["div", "mod", "quot", "rem", "divMod", "quotRem", "integerDiv", "integerMod", "integerQuot", "integerRem"]
    isErrorOcc occ = occ `elem` ["error", "errorWithoutStackTrace", "undefined", "patError", "irrefutPatError", "absentError"]

checkAllPartials ::
    RefinedPluginOpts ->
    [(F.Symbol, F.Sort)] ->
    [F.Expr] ->
    [PartialObligation] ->
    IO RefinedTotalityResult
checkAllPartials _ _ _ [] = pure (RefinedTotal "no reachable partial operations")
checkAllPartials opts params baseGuards (po : rest) = do
    r <- checkPartialReachability opts params (baseGuards ++ poGuards po) (poFailureCond po)
    case r of
        RefinedTotal _ -> checkAllPartials opts params baseGuards rest
        RefinedNotTotal msg -> pure (RefinedNotTotal (poLabel po ++ ": " ++ msg))
        RefinedUnknown msg -> pure (RefinedUnknown (poLabel po ++ ": " ++ msg))

{- | Verify that @failureCond@ (such as @divisor == 0@) is unreachable under the
given preconditions and path guards.
-}
checkPartialReachability ::
    RefinedPluginOpts ->
    [(F.Symbol, F.Sort)] ->
    [F.Expr] ->
    F.Expr ->
    IO RefinedTotalityResult
checkPartialReachability opts params guards failureCond = do
    res <- checkValidityFixpoint opts params [] [] guards (F.PNot failureCond)
    pure $ case res of
        SmtValid -> RefinedTotal "partial failure condition proved unreachable by liquid-fixpoint/Z3"
        SmtCounterexample assigns _ ->
            RefinedNotTotal ("reachable partial failure; counterexample: " ++ formatAssigns assigns)
        SmtUnknown reason -> RefinedUnknown ("Z3 returned unknown: " ++ reason)
        SmtError err -> RefinedUnknown ("Z3 error: " ++ err)

{- | Verify termination of recursive steps by searching numeric and
lexicographic integer ranking measures via @liquid-fixpoint@.
-}
checkMeasureDescent ::
    RefinedPluginOpts ->
    [(F.Symbol, F.Sort)] ->
    [F.Expr] ->
    [RecStep] ->
    IO RefinedTotalityResult
checkMeasureDescent opts params baseGuards steps
    | null steps = pure (RefinedTotal "non-recursive")
    | otherwise =
        let intIndices = [i | (i, (_, s)) <- zip [0 ..] params, s == F.intSort]
            candidates = buildCandidateMeasures params intIndices
         in if null candidates
                then pure (RefinedUnknown "no integer parameters available for numeric ranking measure")
                else tryCandidates candidates
  where
    tryCandidates [] = do
        mbRefute <- checkDefiniteNonDescent
        pure $ case mbRefute of
            Just msg -> RefinedNotTotal msg
            Nothing -> RefinedUnknown "no numeric or lexicographic ranking measure proved termination"
    tryCandidates (cand : rest) = do
        ok <- verifyCandidate cand
        if ok
            then pure (RefinedTotal ("verified well-founded measure: " ++ cmName cand))
            else tryCandidates rest

    verifyCandidate cand = goSteps steps
      where
        goSteps [] = pure True
        goSteps (RecStep gs nextArgs : ss) = do
            let goal = F.PAnd [cmBounded cand, cmDescent cand nextArgs]
            res <- checkValidityFixpoint opts params [] [] (baseGuards ++ gs) goal
            case res of
                SmtValid -> goSteps ss
                _ -> pure False

    checkDefiniteNonDescent = case (params, steps) of
        ([(pSym, s)], [RecStep gs [nextArg]]) | s == F.intSort -> do
            let nonDecr = F.PAtom F.Ge nextArg (F.EVar pSym)
            res <- checkValidityFixpoint opts params [] [] (baseGuards ++ gs) (F.PNot nonDecr)
            pure $ case res of
                SmtCounterexample assigns _ ->
                    Just ("non-decreasing recursive step (" ++ F.showpp pSym ++ " -> " ++ F.showpp nextArg ++ "); counterexample: " ++ formatAssigns assigns)
                _ -> Nothing
        _ -> pure Nothing

buildCandidateMeasures :: [(F.Symbol, F.Sort)] -> [Int] -> [CandidateMeasure]
buildCandidateMeasures params intIndices = singles ++ diffs ++ sums ++ lexPairs
  where
    symAt i = fst (params !! i)
    nameAt i = F.showpp (symAt i)
    varAt i = F.EVar (symAt i)

    singles =
        [ CandidateMeasure
            { cmName = nameAt i
            , cmBounded = F.PAtom F.Ge (varAt i) (eInt 0)
            , cmDescent = \nextArgs ->
                F.PAnd [F.PAtom F.Lt (nextArgs !! i) (varAt i), F.PAtom F.Ge (nextArgs !! i) (eInt 0)]
            }
        | i <- intIndices
        ]
            ++ [ CandidateMeasure
                    { cmName = nameAt i ++ " (positive entry)"
                    , cmBounded = F.PAtom F.Gt (varAt i) (eInt 0)
                    , cmDescent = \nextArgs -> F.PAtom F.Lt (nextArgs !! i) (varAt i)
                    }
               | i <- intIndices
               ]

    diffs =
        [ CandidateMeasure
            { cmName = nameAt hi ++ " - " ++ nameAt lo
            , cmBounded = F.PAtom F.Ge (F.EBin F.Minus (varAt hi) (varAt lo)) (eInt 0)
            , cmDescent = \nextArgs ->
                F.PAtom
                    F.Lt
                    (F.EBin F.Minus (nextArgs !! hi) (nextArgs !! lo))
                    (F.EBin F.Minus (varAt hi) (varAt lo))
            }
        | hi <- intIndices
        , lo <- intIndices
        , hi /= lo
        ]

    sums =
        [ CandidateMeasure
            { cmName = nameAt i ++ " + " ++ nameAt j
            , cmBounded = F.PAtom F.Ge (F.EBin F.Plus (varAt i) (varAt j)) (eInt 0)
            , cmDescent = \nextArgs ->
                F.PAnd
                    [ F.PAtom F.Lt (F.EBin F.Plus (nextArgs !! i) (nextArgs !! j)) (F.EBin F.Plus (varAt i) (varAt j))
                    , F.PAtom F.Ge (F.EBin F.Plus (nextArgs !! i) (nextArgs !! j)) (eInt 0)
                    ]
            }
        | i <- intIndices
        , j <- intIndices
        , i < j
        ]

    lexPairs =
        [ CandidateMeasure
            { cmName = "lex(" ++ nameAt i ++ ", " ++ nameAt j ++ ")"
            , cmBounded = F.PAnd [F.PAtom F.Ge (varAt i) (eInt 0), F.PAtom F.Ge (varAt j) (eInt 0)]
            , cmDescent = \nextArgs ->
                F.PAnd
                    [ F.PAtom F.Ge (nextArgs !! i) (eInt 0)
                    , F.PAtom F.Ge (nextArgs !! j) (eInt 0)
                    , F.POr
                        [ F.PAtom F.Lt (nextArgs !! i) (varAt i)
                        , F.PAnd [F.PAtom F.Eq (nextArgs !! i) (varAt i), F.PAtom F.Lt (nextArgs !! j) (varAt j)]
                        ]
                    ]
            }
        | i <- intIndices
        , j <- intIndices
        , i /= j
        ]

formatAssigns :: [(F.Symbol, String)] -> String
formatAssigns [] = "(model available)"
formatAssigns xs = intercalate ", " [F.showpp k ++ " = " ++ v | (k, v) <- xs]
