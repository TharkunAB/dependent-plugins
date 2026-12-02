{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -O1 -fwrite-source-equations -fwrite-totality #-}

-- | Non-total function compiled WITH @-fwrite-totality@ (@VerdictNotTotal@).
module PartialDefs (
    badRec,
) where

-- | Diverging recursion: GHC records @VerdictNotTotal@.
badRec :: Integer -> Integer
badRec n = badRec (n + 1)
