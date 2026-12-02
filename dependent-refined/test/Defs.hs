{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE MagicHash #-}
{-# OPTIONS_GHC -O1 -fwrite-source-equations -fwrite-totality #-}

{- | Ordinary Haskell definitions compiled with @-fwrite-source-equations@ and
@-fwrite-totality@ (zero @{-@ reflect @-}@ pragmas). All definitions here carry
GHC's 'VerdictTotal' and export their bodies so importers can unfold them.
-}
module Defs where

import GHC.Exts (Int (I#), (>=#))

-- | Peano natural numbers.
data Nat = Z | S Nat
    deriving (Eq, Show)

-- | Structural addition on Peano 'Nat' (@SourceTable@ closed family + @VerdictTotal@).
plus :: Nat -> Nat -> Nat
plus Z y = y
plus (S n) y = S (plus n y)

-- | Double a Peano 'Nat' (@SourceTable@ + @VerdictTotal@).
doubleNat :: Nat -> Nat
doubleNat n = plus n n

-- | Maximum of two 64-bit 'Int's using total primitive comparison (@VerdictTotal@).
intMax :: Int -> Int -> Int
intMax (I# a) (I# b) = case a >=# b of
    1# -> I# a
    _ -> I# b
