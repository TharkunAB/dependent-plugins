{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}

module RefinedNumericRanks (
    intCountdown,
    naturalCountdown,
    primitiveNaturalCountdown,
    intCountdownProof,
    naturalCountdownProof,
    intProofForThree,
    naturalProofForThree,
    negativeNaturalProof,
    wrapAtMaxBound,
    unguardedNaturalSub,
) where

import Data.Type.Equality ((:~:) (Refl))
import GHC.Num.Natural (naturalAdd, naturalGt, naturalSubThrow)
import Numeric.Natural (Natural)

{-# TOTAL intCountdown #-}
{-# NOINLINE intCountdown #-}
intCountdown :: Int -> Int
intCountdown n
    | n > 0 = 1 + intCountdown (n - 1)
    | otherwise = 0

{-# TOTAL naturalCountdown #-}
{-# NOINLINE naturalCountdown #-}
naturalCountdown :: Natural -> Natural
naturalCountdown n
    | n > 0 = 1 + naturalCountdown (n - 1)
    | otherwise = 0

{-# TOTAL primitiveNaturalCountdown #-}
primitiveNaturalCountdown :: Natural -> Natural
primitiveNaturalCountdown n
    | naturalGt n 0 = naturalAdd 1 (primitiveNaturalCountdown (naturalSubThrow n 1))
    | otherwise = 0

{-# TOTAL intCountdownProof #-}
{-# NOINLINE intCountdownProof #-}
intCountdownProof :: Int -> 'True :~: 'True
intCountdownProof n
    | n > 0 = intCountdownProof (n - 1)
    | otherwise = Refl

{-# TOTAL naturalCountdownProof #-}
{-# NOINLINE naturalCountdownProof #-}
naturalCountdownProof :: Natural -> 'True :~: 'True
naturalCountdownProof n
    | n > 0 = naturalCountdownProof (n - 1)
    | otherwise = Refl

{-# TOTAL intProofForThree #-}
{-# NOINLINE intProofForThree #-}
intProofForThree :: 'True :~: 'True
intProofForThree = intCountdownProof 3

{-# TOTAL naturalProofForThree #-}
{-# NOINLINE naturalProofForThree #-}
naturalProofForThree :: 'True :~: 'True
naturalProofForThree = naturalCountdownProof 3

-- This conversion raises underflow before the proof can inspect the value.
{-# NOINLINE negativeNaturalProof #-}
negativeNaturalProof :: 'True :~: 'True
negativeNaturalProof = naturalCountdownProof (fromInteger (-1))

-- Only maxBound can enter this branch and call itself with the same argument.
{-# NOINLINE wrapAtMaxBound #-}
wrapAtMaxBound :: Int -> Int
wrapAtMaxBound n =
    if n > 0
        then if n + 1 <= 0 then wrapAtMaxBound n else 0
        else 0

-- The recursive calls decrease, but the base case raises underflow.
{-# NOINLINE unguardedNaturalSub #-}
unguardedNaturalSub :: Natural -> Natural
unguardedNaturalSub n
    | n > 0 = 1 + unguardedNaturalSub (n - 1)
    | otherwise = n - 1
