{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

{- |
Module      : Dependent.Plugin.Refined.Totality
Description : liquid-fixpoint backed termination measure and refinement-totality analyzer
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Standalone Core totality analyzer designed to plug directly into GHC's
@totalityCheckPlugin@ hook, backed by @liquid-fixpoint@'s SMT solver:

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

    -- * Direct Fixpoint verification entry points
    RecStep (..),
    checkMeasureDescent,
    checkPartialReachability,
) where

import Data.List (intercalate)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)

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

import GHC.Core.Predicate (Pred (ClassPred), classifyPredType, isDictId)
import GHC.Plugins hiding (TcPlugin, msg, (<>))
import GHC.Types.Unique (getKey)

{- Note [Three-way totality verdict for totalityCheckPlugin]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
RefinedTotalityResult matches GHC's three-way totality plugin protocol:

  * RefinedTotal reason     -> TotalityPluginTotal "dependent-refined"
  * RefinedNotTotal details -> TotalityPluginNotTotal "dependent-refined" (text details)
  * RefinedUnknown reason   -> TotalityPluginUnknown
-}

-- | Three-way totality verification result designed for @totalityCheckPlugin@.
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
            altParts <- mapM (goAlt env guards scrut bndr) alts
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
