{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Wno-inline-rule-shadowing -Wno-orphans #-}
{-# OPTIONS_GHC -fplugin-opt=Dependent.Plugin.Refined:measure=Fuel/Done:0/Heavy:2+1@0/Light:1+1@0 #-}

module RefinedTotalityRule (Fuel (..), rewritten, rewrittenMeasure) where

import GHC.Num.Integer (integerAdd, integerGt, integerLe, integerLt, integerSub)

{-# RULES "reverse countdown" forall a b. integerSub a b = integerAdd a b #-}

rewritten :: Integer -> Integer
rewritten n
    | integerLe n 0 = 0
    | otherwise = rewritten (integerSub n 1)

data Fuel = Done | Heavy Fuel | Light Fuel

rewrittenMeasure :: Fuel -> Integer -> Integer
rewrittenMeasure fuel n
    | integerLt n 0 = 0
    | integerGt n 0 = integerAdd 1 (rewrittenMeasure fuel (integerSub n 1))
    | otherwise = case fuel of
        Done -> 0
        Heavy rest -> rewrittenMeasure (Light rest) 3
        Light rest -> rewrittenMeasure rest 3
