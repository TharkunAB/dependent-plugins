{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE FlexibleContexts #-}
{-# OPTIONS_GHC -Wno-simplifiable-class-constraints #-}

module RefinedTotalityProvider (
    countdown,
    countdownProof,
    proofForFive,
    diverges,
    partialBase,
    divergentBase,
    otherOperator,
    otherDictionary,
) where

import Data.Type.Equality ((:~:) (Refl))
import GHC.Num.Integer (integerAdd, integerLe, integerSub)
import Prelude hiding ((-))

{-# TOTAL countdown #-}
{-# NOINLINE countdown #-}
countdown :: Integer -> Integer
countdown n
    | integerLe n 0 = 0
    | otherwise = countdown (integerSub n 1)

{-# TOTAL countdownProof #-}
{-# NOINLINE countdownProof #-}
countdownProof :: Integer -> 'True :~: 'True
countdownProof n
    | integerLe n 0 = Refl
    | otherwise = countdownProof (integerSub n 1)

-- This closed proof inherits the proof checker's verdict.
{-# TOTAL proofForFive #-}
{-# NOINLINE proofForFive #-}
proofForFive :: 'True :~: 'True
proofForFive = countdownProof 5

{-# NOINLINE diverges #-}
diverges :: Integer -> Integer
diverges n = diverges (integerAdd n 1)

partialBase :: Integer -> Integer
partialBase n
    | integerLe n 0 = error "partial base"
    | otherwise = partialBase (integerSub n 1)

divergentBase :: Integer -> Integer
divergentBase n
    | integerLe n 0 = divergentBase n
    | otherwise = divergentBase (integerSub n 1)

otherOperator :: Integer -> Integer
otherOperator n
    | integerLe n 0 = 0
    | otherwise = otherOperator (n - 1)

-- The same occurrence name as the standard operator has different semantics.
{-# NOINLINE (-) #-}
(-) :: Integer -> Integer -> Integer
a - b = a + b

-- The constraint supplies a lexical dictionary, apart from the standard instance.
otherDictionary :: Num Integer => Integer -> Integer
otherDictionary n
    | integerLe n 0 = 0
    | otherwise = otherDictionary (n + 1)
