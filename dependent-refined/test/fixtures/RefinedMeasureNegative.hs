{-# LANGUAGE DependentTypes #-}

module RefinedMeasureNegative (
    boundLost,
    helperCall,
    loopLeft,
    loopRight,
    malformedMeasure,
    missingBranch,
) where

import GHC.Num.Integer (integerAdd, integerGt, integerLt, integerSub)

data Fuel = Done | Heavy Fuel | Light Fuel

{-# NOINLINE loopLeft #-}
loopLeft :: Fuel -> Integer
loopLeft Done = 0
loopLeft (Heavy rest) = integerAdd 1 (loopRight (Light rest))
loopLeft (Light rest) = loopRight rest

{-# NOINLINE loopRight #-}
loopRight :: Fuel -> Integer
loopRight Done = 0
loopRight (Heavy rest) = loopLeft rest
loopRight (Light rest) = loopLeft (Heavy rest)

{-# NOINLINE boundLost #-}
boundLost :: Fuel -> Integer -> Integer
boundLost fuel n =
    if integerGt n 0
        then case fuel of
            Done -> n
            Heavy rest -> boundLost (Light rest) n
            Light rest -> boundLost rest n
        else integerAdd 1 (boundLost fuel (integerSub n 1))

{-# NOINLINE helper #-}
helper :: Fuel -> Fuel
helper _ = error "opaque helper"

{-# NOINLINE helperCall #-}
helperCall :: Fuel -> Integer
helperCall Done = 0
helperCall (Heavy rest) = integerAdd 1 (helperCall (helper rest))
helperCall (Light rest) = helperCall rest

{-# NOINLINE missingBranch #-}
missingBranch :: Fuel -> Integer
missingBranch Done = 0
missingBranch (Heavy rest) = integerAdd 1 (missingBranch (Light rest))
missingBranch (Light rest) =
    if integerLt (missingBranch rest) 0 then error "partial result" else 0

data Invalid = Seed | Extend Invalid

{-# NOINLINE malformedMeasure #-}
malformedMeasure :: Invalid -> Integer
malformedMeasure Seed = 0
malformedMeasure (Extend rest) = integerAdd 1 (malformedMeasure rest)
