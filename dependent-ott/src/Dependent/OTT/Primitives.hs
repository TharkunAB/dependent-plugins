{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fwrite-source-equations -fwrite-totality #-}

{- | Certified total primitive functions with body exports for "Dependent.OTT".

Kept in an internal module imported by "Dependent.OTT" so that GADT
declarations in "Dependent.OTT" (such as 'Dependent.OTT.ObsIso') can promote
'(.)' and 'id' directly and so GHC records @VerdictTotal@ in interface files.
-}
module Dependent.OTT.Primitives (
    id (..),
    (.) (..),
    not (..),
    map (..),
    append (..),
    shunt (..),
    reverse (..),
) where

import Prelude (Bool (..))

-- | Total identity function with body exported for type-level reduction.
id :: forall a. a -> a
id x = x

infixr 9 .

-- | Total function composition with body exported for type-level reduction.
(.) :: forall b c a. (b -> c) -> (a -> b) -> a -> c
(.) f g x = f (g x)

-- | Total Boolean negation with body exported for type-level reduction.
not :: Bool -> Bool
not True = False
not False = True

-- | Total list map with body exported for type-level reduction.
map :: forall a b. (a -> b) -> [a] -> [b]
map _ [] = []
map f (x : xs) = f x : map f xs

-- | Total list concatenation with body exported for type-level reduction.
append :: forall a. [a] -> [a] -> [a]
append [] ys = ys
append (x : xs) ys = x : append xs ys

-- | Total reverse-onto-accumulator helper with body exported for type-level reduction.
shunt :: forall a. [a] -> [a] -> [a]
shunt [] acc = acc
shunt (x : xs) acc = shunt xs (x : acc)

-- | Total list reversal with body exported for type-level reduction.
reverse :: forall a. [a] -> [a]
reverse xs = shunt xs []
