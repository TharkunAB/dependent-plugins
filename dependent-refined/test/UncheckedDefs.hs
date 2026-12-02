{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -O1 -fwrite-source-equations #-}

{- | Ordinary 'Integer' definitions compiled with @-O1 -fwrite-source-equations@
without @-fwrite-totality@ (@TotalityUnchecked@). Accepted under default @moral@
mode via exposed Core unfolding PLE, and rejected under @strict-total@.
-}
module UncheckedDefs where

-- | Unchecked increment function for testing @strict-total@ rejection.
uncheckedInc :: Integer -> Integer
uncheckedInc x = x + 1

-- | Absolute value on mathematical 'Integer' (exposed Core unfolding).
absVal :: Integer -> Integer
absVal x = if x < 0 then negate x else x

-- | Maximum of two mathematical 'Integer's (exposed Core unfolding).
maxInt :: Integer -> Integer -> Integer
maxInt a b = if a >= b then a else b
