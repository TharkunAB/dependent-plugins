{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -O1 -fwrite-source-equations -fwrite-totality -fplugin=Dependent.Plugin.Refined #-}

-- | Non-total function compiled WITH @-fwrite-totality@ (@VerdictNotTotal@).
module PartialDefs (
    badRec,
) where

import GHC.Num.Integer (integerAdd)

-- | Diverging recursion: GHC records @VerdictNotTotal@.
badRec :: Integer -> Integer
badRec n = badRec (integerAdd n 1)
