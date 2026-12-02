{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# OPTIONS_GHC -fwrite-source-equations -fwrite-totality #-}

{- | Internal total primitive functions and exact cubical interval for
"Dependent.XTT".

Defining these symbols in a separate module enables GHC Dependent Types to
promote their equations cleanly inside "Dependent.XTT" and exports their
@VerdictTotal@ totality metadata in @.hi@ files.
-}
module Dependent.XTT.Primitives (
    -- * Exact cubical interval
    I (..),

    -- * Natural numbers
    Nat (..),

    -- * Total body-exported combinators
    id (..),
    (.) (..),
    not (..),
    map (..),
    shunt (..),
    reverse (..),
) where

import Prelude (Bool (..), Eq, Ord, Show)

-- | Exact cubical interval with two endpoints, 'I0' and 'I1'.
data I = I0 | I1
    deriving (Eq, Ord, Show)

-- | Peano natural numbers.
data Nat = Zero | Succ Nat
    deriving (Eq, Ord, Show)

-- | Total body-exported identity function.
id :: a -> a
id x = x

-- | Total body-exported function composition.
(.) :: (b -> c) -> (a -> b) -> a -> c
(f . g) x = f (g x)

infixr 9 .

-- | Total body-exported Boolean negation.
not :: Bool -> Bool
not True = False
not False = True

-- | Total body-exported list map.
map :: (a -> b) -> [a] -> [b]
map _ [] = []
map f (x : xs) = f x : map f xs

-- | Total body-exported tail-recursive list reversal accumulator.
shunt :: [a] -> [a] -> [a]
shunt [] acc = acc
shunt (x : xs) acc = shunt xs (x : acc)

-- | Total body-exported list reversal defined via 'shunt'.
reverse :: [a] -> [a]
reverse xs = shunt xs []
