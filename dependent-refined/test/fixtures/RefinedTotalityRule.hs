{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Wno-inline-rule-shadowing -Wno-orphans #-}

module RefinedTotalityRule (rewritten) where

import GHC.Num.Integer (integerAdd, integerLe, integerSub)

{-# RULES "reverse countdown" forall a b. integerSub a b = integerAdd a b #-}

rewritten :: Integer -> Integer
rewritten n
    | integerLe n 0 = 0
    | otherwise = rewritten (integerSub n 1)
