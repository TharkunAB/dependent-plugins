{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -fno-omit-interface-pragmas #-}

module RefinedHelperProvider (N (..), half (..), log2 (..), branching, proofForFour) where

import Data.Type.Equality ((:~:) (Refl))
import GHC.Num.Integer (integerAdd)

data N = Z | S N
    deriving (Eq, Show)

{-# TOTAL half #-}
{-# INLINABLE half #-}
half :: N -> N
half Z = Z
half (S Z) = Z
half (S (S n)) = S (half n)

{-# TOTAL log2 #-}
log2 :: N -> N
log2 Z = Z
log2 (S n) = S (log2 (half n))

{-# TOTAL halveList #-}
{-# INLINABLE halveList #-}
halveList :: [Integer] -> [Integer]
halveList [] = []
halveList [_] = []
halveList (x : _ : xs) = x : halveList xs

{-# TOTAL branching #-}
branching :: [Integer] -> Integer
branching [] = 0
branching xs@(_ : _) =
    integerAdd 1 (integerAdd (branching (halveList xs)) (branching (halveList xs)))

{-# TOTAL log2Proof #-}
{-# NOINLINE log2Proof #-}
log2Proof :: N -> 'True :~: 'True
log2Proof Z = Refl
log2Proof (S n) = log2Proof (half n)

{-# TOTAL proofForFour #-}
{-# NOINLINE proofForFour #-}
proofForFour :: 'True :~: 'True
proofForFour = log2Proof (S (S (S (S Z))))
