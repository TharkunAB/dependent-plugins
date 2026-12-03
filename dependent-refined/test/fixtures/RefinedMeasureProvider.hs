{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -fplugin-opt=Dependent.Plugin.Refined:measure=Fuel/Done:0/Heavy:2+1@0/Light:1+1@0 #-}
{-# OPTIONS_GHC -fplugin-opt=Dependent.Plugin.Refined:measure=Tree/Leaf:0/Fork:1+1@0+1@1 #-}

module RefinedMeasureProvider (
    Fuel (..),
    Tree (..),
    forks,
    weighted,
    lexicographic,
    left,
    right,
    proofForFuel,
) where

import Data.Type.Equality ((:~:) (Refl))
import GHC.Num.Integer (integerAdd, integerGt, integerLt, integerSub)

data Fuel = Done | Heavy Fuel | Light Fuel

data Tree = Leaf | Fork Tree Tree

{-# TOTAL forks #-}
{-# NOINLINE forks #-}
forks :: Tree -> Integer
forks Leaf = 0
forks (Fork a b) = integerAdd 1 (integerAdd (forks a) (forks b))

{-# TOTAL weighted #-}
{-# NOINLINE weighted #-}
weighted :: Fuel -> Integer
weighted Done = 0
weighted (Heavy rest) = integerAdd 1 (weighted (Light rest))
weighted (Light Done) = 0
weighted (Light (Heavy rest)) = integerAdd 1 (weighted (Heavy rest))
weighted (Light (Light rest)) = integerAdd 1 (weighted (Light rest))

{-# TOTAL lexicographic #-}
{-# NOINLINE lexicographic #-}
lexicographic :: Fuel -> Integer -> Integer
lexicographic fuel n =
    if integerLt n 0
        then 0
        else
            if integerGt n 0
                then integerAdd 1 (lexicographic fuel (integerSub n 1))
                else case fuel of
                    Done -> 0
                    Heavy rest -> lexicographic (Light rest) 3
                    Light rest -> lexicographic rest 3

{-# TOTAL left #-}
{-# NOINLINE left #-}
left :: Fuel -> Integer
left Done = 0
left (Heavy rest) = integerAdd 1 (right (Light rest))
left (Light rest) = right rest

{-# TOTAL right #-}
{-# NOINLINE right #-}
right :: Fuel -> Integer
right Done = 0
right (Heavy rest) = left (Light rest)
right (Light rest) = integerAdd 1 (left rest)

{-# TOTAL measureProof #-}
{-# NOINLINE measureProof #-}
measureProof :: Fuel -> 'True :~: 'True
measureProof Done = Refl
measureProof (Heavy rest) = measureProof (Light rest)
measureProof (Light Done) = Refl
measureProof (Light (Heavy rest)) = measureProof (Heavy rest)
measureProof (Light (Light rest)) = measureProof (Light rest)

{-# TOTAL proofForFuel #-}
{-# NOINLINE proofForFuel #-}
proofForFuel :: 'True :~: 'True
proofForFuel = measureProof (Heavy (Heavy Done))
