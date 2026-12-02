{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}

{-@ LIQUID "--ple" @-}

module ImportedSpecs (
    Nat (..),
    Vec (..),
    vecToList,
    plus (..),
    mul (..),
    isEvenNat (..),
    halfNat (..),
    accPlus (..),
    reverseNat (..),
    revAcc (..),
    appendNat (..),
    addInt (..),
    mulInt (..),
    doubleInt (..),
    geZeroInt (..),
    isEvenInt (..),
    absInt (..),
    opaqueNatFn,
    plusRightZero,
    plusSuccRight,
    plusComm,
    plusAssoc,
    mulRightZero,
    mulRightSucc,
    mulDistrib,
    accPlusStep,
    accPlusEq,
    appendRightNil,
    appendAssoc,
    revAccEq,
    halfEvenLemma,
    opaqueIdLaw,
) where

import Dependent.Liquid.ProofCombinators (
    Proof,
    QED (..),
    impossible,
    trivial,
    (***),
    (===),
    (?),
 )

-- ---------------------------------------------------------------------------
-- Algebraic Datatypes & Structural / Non-Structural Functions
-- ---------------------------------------------------------------------------

data Nat = Zero | Succ Nat
    deriving (Eq, Ord, Show)

data Vec a (n :: Nat) where
    VNil :: Vec a Zero
    VCons :: a -> Vec a n -> Vec a (Succ n)

vecToList :: Vec a n -> [a]
vecToList VNil = []
vecToList (VCons x xs) = x : vecToList xs

{-@ reflect plus @-}
plus :: Nat -> Nat -> Nat
plus Zero n = n
plus (Succ m) n = Succ (plus m n)

{-@ reflect mul @-}
mul :: Nat -> Nat -> Nat
mul Zero _ = Zero
mul (Succ m) n = plus n (mul m n)

{-@ measure isEvenNat @-}
isEvenNat :: Nat -> Bool
isEvenNat Zero = True
isEvenNat (Succ n) = not (isEvenNat n)

{-@ reflect halfNat @-}
halfNat :: Nat -> Nat
halfNat Zero = Zero
halfNat (Succ Zero) = Zero
halfNat (Succ (Succ n)) = Succ (halfNat n)

-- | Tail-recursive accumulator addition.

{-@ reflect accPlus @-}
accPlus :: Nat -> Nat -> Nat
accPlus Zero acc = acc
accPlus (Succ k) acc = accPlus k (Succ acc)

{-@ reflect appendNat @-}
appendNat :: [Nat] -> [Nat] -> [Nat]
appendNat [] ys = ys
appendNat (x : xs) ys = x : appendNat xs ys

{-@ reflect reverseNat @-}
reverseNat :: [Nat] -> [Nat]
reverseNat [] = []
reverseNat (x : xs) = appendNat (reverseNat xs) [x]

{-@ reflect revAcc @-}
revAcc :: [Nat] -> [Nat] -> [Nat]
revAcc [] acc = acc
revAcc (x : xs) acc = revAcc xs (x : acc)

addInt :: Int -> Int -> Int
addInt x y = x + y

mulInt :: Int -> Int -> Int
mulInt x y = x * y

{-@ reflect doubleInt @-}
doubleInt :: Int -> Int
doubleInt k = 2 * k

{-@ reflect geZeroInt @-}
geZeroInt :: Int -> Bool
geZeroInt x = x >= 0

{-@ reflect isEvenInt @-}
isEvenInt :: Int -> Bool
isEvenInt n = n `mod` 2 == 0

{-@ reflect absInt @-}
absInt :: Int -> Int
absInt x = if x < 0 then negate x else x

{-@ measure opaqueNatFn :: ImportedSpecs.Nat -> ImportedSpecs.Nat @-}
opaqueNatFn :: Nat -> Nat
opaqueNatFn n = n
{-# NOINLINE opaqueNatFn #-}

-- ---------------------------------------------------------------------------
-- Refinement Type Aliases & Verified Liquid Haskell Lemmas
-- ---------------------------------------------------------------------------

{-@ type EvenNat = { v : ImportedSpecs.Nat | isEvenNat v } @-}

{-@ plusRightZero :: m:ImportedSpecs.Nat -> { plus m Zero == m } @-}
plusRightZero :: Nat -> Proof
plusRightZero Zero = trivial
plusRightZero (Succ m) = plusRightZero m

{-@ plusSuccRight :: m:ImportedSpecs.Nat -> n:ImportedSpecs.Nat -> { plus m (Succ n) == Succ (plus m n) } @-}
plusSuccRight :: Nat -> Nat -> Proof
plusSuccRight Zero _ = trivial
plusSuccRight (Succ m) n = plusSuccRight m n

{-@ plusComm :: m:ImportedSpecs.Nat -> n:ImportedSpecs.Nat -> { plus m n == plus n m } @-}
plusComm :: Nat -> Nat -> Proof
plusComm Zero n = plusRightZero n
plusComm (Succ m) n =
    plus (Succ m) n
        === Succ (plus m n)
        ? plusComm m n
        === Succ (plus n m)
        ? plusSuccRight n m
        === plus n (Succ m)
        *** QED

{-@ plusAssoc :: a:ImportedSpecs.Nat -> b:ImportedSpecs.Nat -> c:ImportedSpecs.Nat -> { plus (plus a b) c == plus a (plus b c) } @-}
plusAssoc :: Nat -> Nat -> Nat -> Proof
plusAssoc Zero _ _ = trivial
plusAssoc (Succ a) b c = plusAssoc a b c

{-@ mulRightZero :: m:ImportedSpecs.Nat -> { mul m Zero == Zero } @-}
mulRightZero :: Nat -> Proof
mulRightZero Zero = trivial
mulRightZero (Succ m) = mulRightZero m

{-@ plusSwap4 :: a:ImportedSpecs.Nat -> b:ImportedSpecs.Nat -> c:ImportedSpecs.Nat -> d:ImportedSpecs.Nat -> { plus (plus a b) (plus c d) == plus (plus a c) (plus b d) } @-}
plusSwap4 :: Nat -> Nat -> Nat -> Nat -> Proof
plusSwap4 a b c d =
    plusAssoc a b (plus c d)
        ? plusAssoc b c d
        ? plusComm b c
        ? plusAssoc c b d
        ? plusAssoc a c (plus b d)

{-@ mulRightSucc :: m:ImportedSpecs.Nat -> n:ImportedSpecs.Nat -> { mul m (Succ n) == plus m (mul m n) } @-}
mulRightSucc :: Nat -> Nat -> Proof
mulRightSucc Zero _ = trivial
mulRightSucc (Succ m) n =
    mulRightSucc m n
        ? plusAssoc n m (mul m n)
        ? plusComm n m
        ? plusAssoc m n (mul m n)

{-@ mulDistrib :: a:ImportedSpecs.Nat -> b:ImportedSpecs.Nat -> c:ImportedSpecs.Nat -> { mul a (plus b c) == plus (mul a b) (mul a c) } @-}
mulDistrib :: Nat -> Nat -> Nat -> Proof
mulDistrib Zero _ _ = trivial
mulDistrib (Succ a) b c =
    mulDistrib a b c
        ? plusSwap4 b c (mul a b) (mul a c)

{-@ accPlusStep :: m:ImportedSpecs.Nat -> n:ImportedSpecs.Nat -> { accPlus m (Succ n) == Succ (accPlus m n) } @-}
accPlusStep :: Nat -> Nat -> Proof
accPlusStep Zero _ = trivial
accPlusStep (Succ m) n = accPlusStep m (Succ n)

{-@ accPlusEq :: m:ImportedSpecs.Nat -> n:ImportedSpecs.Nat -> { accPlus m n == plus m n } @-}
accPlusEq :: Nat -> Nat -> Proof
accPlusEq Zero _ = trivial
accPlusEq (Succ m) n = accPlusEq m n ? accPlusStep m n

{-@ appendRightNil :: xs:[ImportedSpecs.Nat] -> { appendNat xs [] == xs } @-}
appendRightNil :: [Nat] -> Proof
appendRightNil [] = trivial
appendRightNil (_ : xs) = appendRightNil xs

{-@ appendAssoc :: xs:[ImportedSpecs.Nat] -> ys:[ImportedSpecs.Nat] -> zs:[ImportedSpecs.Nat] -> { appendNat (appendNat xs ys) zs == appendNat xs (appendNat ys zs) } @-}
appendAssoc :: [Nat] -> [Nat] -> [Nat] -> Proof
appendAssoc [] _ _ = trivial
appendAssoc (_ : xs) ys zs = appendAssoc xs ys zs

{-@ revAccGen :: xs:[ImportedSpecs.Nat] -> acc:[ImportedSpecs.Nat] -> { revAcc xs acc == appendNat (reverseNat xs) acc } @-}
revAccGen :: [Nat] -> [Nat] -> Proof
revAccGen [] _ = trivial
revAccGen (x : xs) acc =
    revAccGen xs (x : acc)
        ? appendAssoc (reverseNat xs) [x] acc

{-@ revAccEq :: xs:[ImportedSpecs.Nat] -> { revAcc xs [] == reverseNat xs } @-}
revAccEq :: [Nat] -> Proof
revAccEq xs = revAccGen xs [] ? appendRightNil (reverseNat xs)

-- | Precondition-guarded Liquid lemma using 'impossible' on the unreachable odd branch.

{-@ halfEvenLemma :: n:EvenNat -> { plus (halfNat n) (halfNat n) == n } @-}
halfEvenLemma :: Nat -> Proof
halfEvenLemma Zero = trivial
halfEvenLemma (Succ Zero) = impossible "Succ Zero cannot satisfy EvenNat"
halfEvenLemma (Succ (Succ n)) =
    halfEvenLemma n
        ? plusSuccRight (halfNat n) (halfNat n)

-- | Unverified Liquid assumption: rejected by 'byLiquid', accepted only via 'liquidAssume'.

{-@ assume opaqueIdLaw :: n:ImportedSpecs.Nat -> { opaqueNatFn n == n } @-}
opaqueIdLaw :: Nat -> Proof
opaqueIdLaw _ = trivial
