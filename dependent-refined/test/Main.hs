{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined #-}

module Main (main) where

import Control.Exception (TypeError (..), evaluate, try)
import Data.Type.Equality ((:~:) (Refl))
import DeferredNegatives (
    negIntOverflow,
    negLiteralFail,
    negPartialFun,
    negSubtypingFail,
 )
import Defs (Nat (..))
import Dependent.Plugin.Refined (defaultRefinedPluginOpts)
import Dependent.Plugin.Refined.Totality (
    RecStep (..),
    RefinedTotalityResult (..),
    checkMeasureDescent,
    checkPartialReachability,
 )
import Dependent.Refined (Refined (..), unrefine, (.>))
import Language.Fixpoint.Types qualified as F
import RefinedClient
import StrictTotalNegative (negUncheckedStrict)
import System.Exit (exitFailure)

assertEq :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEq label expected actual
    | expected == actual = putStrLn ("  [PASS] " ++ label)
    | otherwise = do
        putStrLn ("  [FAIL] " ++ label ++ ": expected " ++ show expected ++ ", got " ++ show actual)
        exitFailure

assertRefl :: String -> (a :~: b) -> IO ()
assertRefl label Refl = putStrLn ("  [PASS] " ++ label)

assertDeferredTypeError :: String -> a -> IO ()
assertDeferredTypeError label expr = do
    res <- try @TypeError (evaluate expr)
    case res of
        Left _ -> putStrLn ("  [PASS] " ++ label ++ " (rejected via deferred TypeError)")
        Right _ -> do
            putStrLn ("  [FAIL] " ++ label ++ ": unexpectedly succeeded without TypeError")
            exitFailure

main :: IO ()
main = do
    putStrLn "=== dependent-refined test suite ==="

    putStrLn "1. Constraint-style implicit subtyping & path-sensitive branching:"
    assertEq "divByPositive 42 7" 6 (divByPositive 42 7)
    assertEq "safeDivOrZero 42 7" 6 (safeDivOrZero 42 7)
    assertEq "safeDivOrZero 42 0" 0 (safeDivOrZero 42 0)
    assertEq "safeDivOrZero 42 (-3)" 0 (safeDivOrZero 42 (-3))
    assertEq "safeDivChecked 42 0" 0 (safeDivChecked 42 0)
    assertEq "safeDivChecked 42 (-6)" (-7) (safeDivChecked 42 (-6))
    assertEq "caseBoolBranch True 10" 11 (caseBoolBranch True 10)
    assertEq "caseBoolBranch False 10" 9 (caseBoolBranch False 10)

    putStrLn "2. First-class Refined containers, weaken, withRefined, bySmt:"
    assertEq "sumPositives posList" 45 (sumPositives posList)
    assertEq "widenToNonNeg" [1, 2, 42] (map (unrefine . widenToNonNeg) posList)
    assertEq "divByRefined 84 (head posList)" 84 (divByRefined 84 (case posList of (h : _) -> h; [] -> error "empty"))
    assertRefl "addCommProof 3 5" (addCommProof 3 5)
    assertRefl "mulDistEq 2 3 4" (mulDistEq 2 3 4)
    assertEq "integerNoOverflow 5" 6 (unrefine (integerNoOverflow 5))
    assertEq "intSafeBound 41" 42 (unrefine (intSafeBound 41))

    putStrLn "3. Layer 2 typeEvalPlugin pure predicate algebra:"
    assertRefl "andTrueRight" (andTrueRight @'True)
    assertRefl "andFalseRight" (andFalseRight @'True)
    assertRefl "andIdem" (andIdem @'False)
    assertRefl "orTrueRight" (orTrueRight @'False)
    assertRefl "orFalseRight" (orFalseRight @'True)
    assertRefl "orIdem" (orIdem @'True)
    assertRefl "doubleNot" (doubleNot @'True)
    assertRefl "impTrueRight" (impTrueRight @'False)
    assertRefl "impRefl" (impRefl @'False)
    assertRefl "subRefl" (subRefl @Integer @(.> 0))

    putStrLn "4. Zero-reflect SourceTable + VerdictTotal PLE:"
    assertEq "absNonNeg (-17)" 17 (unrefine (absNonNeg (-17)))
    assertEq "absNonNeg 9" 9 (unrefine (absNonNeg 9))
    assertRefl "absIdem (-5)" (absIdem (-5))
    assertRefl "maxGeLeft 3 8" (maxGeLeft 3 8)
    assertRefl "maxGeRight 3 8" (maxGeRight 3 8)
    assertRefl "intMaxGeLeft 3 8" (intMaxGeLeft 3 8)
    assertRefl "plusConcrete (2 + 1 = 3)" plusConcrete
    assertRefl "plusStepEq (S Z) Z" (plusStepEq (S Z) Z)

    putStrLn "5. Layer 4 Core CHC / Z3 Spacer unannotated recursive loops:"
    assertEq "countUp 10 5" 15 (unrefine (countUp 10 5))
    assertEq "countUp 10 (-3)" 10 (unrefine (countUp 10 (-3)))
    assertEq "countUpFrom (-5) 10" 5 (unrefine (countUpFrom (-5) 10))
    assertEq "sumDown 5" 15 (unrefine (sumDown 5))

    putStrLn "6. Negative controls (deferred TypeError checks):"
    assertDeferredTypeError "refine (-1) at Integer :| (.> 0)" (case negLiteralFail of MkRefined _ Refl -> ())
    assertDeferredTypeError "Valid (y .>= 0) fails to entail Valid (y .> 0)" (case negSubtypingFail 0 of Refl -> ())
    assertDeferredTypeError "64-bit Int overflow gtInt x 0 ==> gtInt (addInt x 1) 0" (case negIntOverflow 9223372036854775807 of MkRefined _ Refl -> ())
    assertDeferredTypeError "VerdictNotTotal badRec rejected under moral" (case negPartialFun 0 of Refl -> ())
    assertDeferredTypeError "TotalityUnchecked uncheckedInc rejected under strict-total" (case negUncheckedStrict 0 of Refl -> ())

    putStrLn "7. Z3 termination measures & refinement-totality checks (totalityCheckPlugin-ready):"
    testTotalityChecks

    putStrLn "ALL dependent-refined TESTS PASSED!"

assertTotal :: String -> RefinedTotalityResult -> IO ()
assertTotal label = \case
    RefinedTotal why -> putStrLn ("  [PASS] " ++ label ++ " (" ++ why ++ ")")
    other -> do
        putStrLn ("  [FAIL] " ++ label ++ ": expected RefinedTotal, got " ++ show other)
        exitFailure

assertNotTotal :: String -> RefinedTotalityResult -> IO ()
assertNotTotal label = \case
    RefinedNotTotal why -> putStrLn ("  [PASS] " ++ label ++ " (" ++ why ++ ")")
    other -> do
        putStrLn ("  [FAIL] " ++ label ++ ": expected RefinedNotTotal, got " ++ show other)
        exitFailure

testTotalityChecks :: IO ()
testTotalityChecks = do
    let opts = defaultRefinedPluginOpts
        intLit n = F.ECon (F.I n)
    -- 1. Euclidean gcd(a, b) with a > 0, b > 0: decreases a + b
    rGcd <-
        checkMeasureDescent
            opts
            [("a", F.intSort), ("b", F.intSort)]
            [F.PAtom F.Gt (F.EVar "a") (intLit 0), F.PAtom F.Gt (F.EVar "b") (intLit 0)]
            [ RecStep [F.PAtom F.Gt (F.EVar "a") (F.EVar "b")] [F.EBin F.Minus (F.EVar "a") (F.EVar "b"), F.EVar "b"]
            , RecStep [F.PAtom F.Lt (F.EVar "a") (F.EVar "b")] [F.EVar "a", F.EBin F.Minus (F.EVar "b") (F.EVar "a")]
            ]
    assertTotal "Euclidean gcd(a, b) termination measure" rGcd

    -- 2. Repeated-subtraction divMod(x, y) with x >= 0, y > 0: decreases x
    rDivMod <-
        checkMeasureDescent
            opts
            [("x", F.intSort), ("y", F.intSort)]
            [F.PAtom F.Ge (F.EVar "x") (intLit 0), F.PAtom F.Gt (F.EVar "y") (intLit 0)]
            [ RecStep [F.PAtom F.Ge (F.EVar "x") (F.EVar "y")] [F.EBin F.Minus (F.EVar "x") (F.EVar "y"), F.EVar "y"]
            ]
    assertTotal "Repeated-subtraction divMod(x, y) termination measure" rDivMod

    -- 3. Lexicographic pair (m, n) with m >= 0, n >= 0
    rLex <-
        checkMeasureDescent
            opts
            [("m", F.intSort), ("n", F.intSort)]
            [F.PAtom F.Ge (F.EVar "m") (intLit 0), F.PAtom F.Ge (F.EVar "n") (intLit 0)]
            [ RecStep
                [F.PAtom F.Gt (F.EVar "m") (intLit 0), F.PAtom F.Eq (F.EVar "n") (intLit 0)]
                [F.EBin F.Minus (F.EVar "m") (intLit 1), intLit 1]
            , RecStep
                [F.PAtom F.Gt (F.EVar "m") (intLit 0), F.PAtom F.Gt (F.EVar "n") (intLit 0)]
                [F.EVar "m", F.EBin F.Minus (F.EVar "n") (intLit 1)]
            ]
    assertTotal "Lexicographic pair lex(m, n) termination measure" rLex

    -- 4. Diverging recursion badRec(n) = badRec(n + 1): refuted with counterexample
    rBadRec <-
        checkMeasureDescent
            opts
            [("n", F.intSort)]
            []
            [RecStep [] [F.EBin F.Plus (F.EVar "n") (intLit 1)]]
    assertNotTotal "Diverging badRec(n) = badRec(n + 1) refuted" rBadRec

    -- 5. Partial division unreachable under y > 0
    rSafeDiv <-
        checkPartialReachability
            opts
            [("y", F.intSort)]
            [F.PAtom F.Gt (F.EVar "y") (intLit 0)]
            (F.PAtom F.Eq (F.EVar "y") (intLit 0))
    assertTotal "div x y with y > 0 proves divisor = 0 unreachable" rSafeDiv

    -- 6. Partial division reachable under y >= 0 (counterexample y = 0)
    rUnsafeDiv <-
        checkPartialReachability
            opts
            [("y", F.intSort)]
            [F.PAtom F.Ge (F.EVar "y") (intLit 0)]
            (F.PAtom F.Eq (F.EVar "y") (intLit 0))
    assertNotTotal "div x y with y >= 0 refuted with counterexample y = 0" rUnsafeDiv
