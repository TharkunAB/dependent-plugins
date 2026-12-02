{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -Wno-inaccessible-code -Wno-overlapping-patterns -Wno-unused-imports #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.EqSat -fplugin-opt=Dependent.Plugin.EqSat:trace #-}

module Main (main) where

import Control.Exception (TypeError (..), evaluate, try)
import Data.Type.Equality ((:~:) (Refl))

import DeferredNegatives (
    badAppendComm,
    badConcreteNeq,
    badDropRight,
    badPlusSuccZero,
    badVecCast,
 )
import DeferredStrictFCNegatives (badLawUnderStrictFC)
import Defs (
    Nat (..),
    TaggedList (..),
    Vec (..),
    append (..),
    lawAppendAssoc,
    lawAppendNilR,
    lawLengthAppend,
    lawPlusAssoc,
    lawPlusComm,
    lawPlusSuccR,
    lawPlusZeroR,
    listLen (..),
    plus (..),
    vToList,
 )
import HigherOrderTests (hoDepFunAlphaZeroR, hoForAllAlphaAssoc, hoFunTyEquiv)
import StrictFCTests (fcCongClosureClassic, fcCongClosurePlus, fcVecCongClosure)
import ZeroUnivCoTests (
    zeroUnivAppendAssoc,
    zeroUnivGivenPlusLaw,
    zeroUnivLengthAppendAC,
    zeroUnivReassoc,
    zeroUnivReassocVec,
 )

-- ---------------------------------------------------------------------------
-- 1. Implicit Bare-Equality Saturation Positive Tests
-- ---------------------------------------------------------------------------

reassocVec ::
    foreach (n :: Nat) (m :: Nat) (k :: Nat) ->
    Vec a (plus n (plus m k)) ->
    Vec a (plus (plus k n) m)
reassocVec _ _ _ v = v

reassocAppend ::
    foreach (xs :: [Nat]) (ys :: [Nat]) (zs :: [Nat]) ->
    TaggedList (append xs (append ys zs)) ->
    TaggedList (append (append xs ys) zs)
reassocAppend _ _ _ t = t

lengthAppendAC ::
    foreach (xs :: [Nat]) (ys :: [Nat]) (zs :: [Nat]) ->
    Vec a (listLen (append xs (append ys zs))) ->
    Vec a (plus (listLen zs) (plus (listLen xs) (listLen ys)))
lengthAppendAC _ _ _ v = v

unfoldAndZeroR :: foreach (m :: Nat) -> plus (Succ m) Zero :~: Succ m
unfoldAndZeroR _ = Refl

givenPlusLaw ::
    foreach (n :: Nat) (m :: Nat) (k :: Nat) ->
    (plus n m ~ k) =>
    plus (Succ m) n :~: Succ k
givenPlusLaw _ _ _ = Refl

appendNilLenZero ::
    foreach (xs :: [Nat]) ->
    listLen (append xs '[]) :~: plus (listLen xs) Zero
appendNilLenZero _ = Refl

-- ---------------------------------------------------------------------------
-- Runtime Harness
-- ---------------------------------------------------------------------------

assert :: String -> Bool -> IO ()
assert label ok
    | ok = pure ()
    | otherwise = error ("Assertion failed: " ++ label)

assertDeferredTypeError :: String -> a -> IO ()
assertDeferredTypeError label thunk = do
    res <- try @TypeError (evaluate thunk)
    case res of
        Left (TypeError msg) ->
            assert (label ++ " non-empty message") (not (null msg))
        Right _ ->
            error ("Expected deferred TypeError for '" ++ label ++ "', but evaluation succeeded!")

sampleVec3 :: Vec Int (Succ (Succ (Succ Zero)))
sampleVec3 = VCons 10 (VCons 20 (VCons 30 VNil))

main :: IO ()
main = do
    -- 1. Implicit bare-equality saturation positive tests
    assert
        "reassocVec preserves elements"
        (vToList (reassocVec (Succ Zero) (Succ Zero) (Succ Zero) sampleVec3) == [10, 20, 30])

    let MkTaggedList tag = reassocAppend (Zero : []) (Zero : []) (Zero : []) (MkTaggedList 42)
    assert "reassocAppend preserves payload" (tag == 42)

    assert
        "lengthAppendAC preserves elements"
        (vToList (lengthAppendAC (Zero : []) (Zero : []) (Zero : []) sampleVec3) == [10, 20, 30])

    () <- case unfoldAndZeroR (Succ (Succ Zero)) of Refl -> pure ()
    () <- case givenPlusLaw (Succ Zero) (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) of Refl -> pure ()
    () <- case appendNilLenZero (Zero : []) of Refl -> pure ()

    -- 2. Zero-UnivCo Core proof terms (strict-fc + -dcore-lint)
    () <- case zeroUnivReassoc (Succ Zero) (Succ (Succ Zero)) (Succ Zero) of Refl -> pure ()
    assert
        "zeroUnivReassocVec preserves elements"
        (vToList (zeroUnivReassocVec (Succ Zero) (Succ Zero) (Succ Zero) sampleVec3) == [10, 20, 30])
    () <- case zeroUnivAppendAssoc (Zero : []) (Zero : []) (Zero : []) of Refl -> pure ()
    assert
        "zeroUnivLengthAppendAC preserves elements"
        (vToList (zeroUnivLengthAppendAC (Zero : []) (Zero : []) (Zero : []) sampleVec3) == [10, 20, 30])
    () <- case zeroUnivGivenPlusLaw (Succ Zero) (Succ (Succ Zero)) (Succ (Succ (Succ Zero))) of Refl -> pure ()

    -- 3. Pure System FC bare-equality congruence closure (strict-fc + -dcore-lint)
    let _checkFC1 ::
            foreach (f :: Nat -> Nat) (x :: Nat) ->
            (f (f (f x)) ~ x, f (f x) ~ x) =>
            f x :~: x
        _checkFC1 = fcCongClosureClassic
        _checkFC2 ::
            foreach (f :: Nat -> Nat) (m :: Nat) (n :: Nat) ->
            (f (f (f m)) ~ m, f (f m) ~ m) =>
            plus (Succ (f m)) n :~: Succ (plus m n)
        _checkFC2 = fcCongClosurePlus
        _checkFC3 ::
            foreach (f :: Nat -> Nat) (n :: Nat) ->
            (f (f (f n)) ~ n, f (f n) ~ n) =>
            Vec Int (f n) ->
            Vec Int n
        _checkFC3 = fcVecCongClosure
    () <- pure ()

    -- 4. Higher-order binder-aware SlottedEGraph proofs
    () <- case hoDepFunAlphaZeroR of Refl -> pure ()
    () <- case hoForAllAlphaAssoc @Zero @(Succ Zero) of Refl -> pure ()
    () <- case hoFunTyEquiv Zero (Succ Zero) Zero of Refl -> pure ()

    -- 5. Negative tests (deferred type errors must all fire)
    assertDeferredTypeError "badPlusSuccZero" badPlusSuccZero
    assertDeferredTypeError "badDropRight" badDropRight
    assertDeferredTypeError "badVecCast" badVecCast
    assertDeferredTypeError "badAppendComm" badAppendComm
    assertDeferredTypeError "badConcreteNeq" badConcreteNeq
    assertDeferredTypeError "badLawUnderStrictFC" badLawUnderStrictFC

    putStrLn "dependent-eqsat-test: ALL PASSED"
