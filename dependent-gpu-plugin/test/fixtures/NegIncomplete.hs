{-# OPTIONS_GHC -fplugin=Dependent.Plugin.GoI #-}

module NegIncomplete (badIncomplete) where

import Dependent.GoI (runViaGoI)

partialBool :: Bool -> Bool
partialBool b = case b of
    True -> False

badIncomplete :: Bool -> IO Bool
badIncomplete = runViaGoI partialBool
