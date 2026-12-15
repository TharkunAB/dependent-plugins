{-# OPTIONS_GHC -fplugin=Dependent.Plugin.GoI #-}

module NegPartial (badPartial) where

import Data.Word (Word32)
import Dependent.GoI (runViaGoI)

boom :: Word32 -> Word32
boom x = if x == 0 then error "partial error" else x + 1

badPartial :: Word32 -> IO Word32
badPartial = runViaGoI boom
