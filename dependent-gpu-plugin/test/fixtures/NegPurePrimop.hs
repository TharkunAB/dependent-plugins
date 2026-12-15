{-# OPTIONS_GHC -fplugin=Dependent.Plugin.GoI -fplugin-opt=Dependent.Plugin.GoI:pure #-}

module NegPurePrimop (badPurePrimop) where

import Data.Word (Word32)
import Dependent.GoI (runViaGoI)

addOne :: Word32 -> Word32
addOne x = x + 1

badPurePrimop :: Word32 -> IO Word32
badPurePrimop = runViaGoI addOne
