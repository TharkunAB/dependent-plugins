{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# OPTIONS_GHC -fwrite-source-equations -fwrite-totality #-}

{- | Helper definitions for @dependent-ott-test@.

Defines custom algebraic datatypes with zero manual @type instance ObsEqRep@
declarations (to exercise automatic @typeEvalPlugin@ reduction) and total
permutations for observational isomorphisms.
-}
module Defs (
    Color (..),
    Box (..),
    Tagged (..),
    Prop (..),
    ListProp (..),
    flipColor (..),
    unflipColor (..),
) where

import GHC.Matchability (U)
import Prelude (Bool, Eq, Int, Show)

-- | Three-constructor enumeration with no manual 'ObsEqRep' instance.
data Color = R | G | B
    deriving (Eq, Show)

-- | Two-field polymorphic product with no manual 'ObsEqRep' instance.
data Box a = MkBox a a
    deriving (Eq, Show)

-- | Polymorphic sum type with no manual 'ObsEqRep' instance.
data Tagged a b = TagLeft a | TagRight b
    deriving (Eq, Show)

-- | Function-indexed predicate over @Bool %U -> Bool@ for transport tests.
newtype Prop (f :: Bool %U -> Bool) = MkProp {unProp :: Int}
    deriving (Eq, Show)

-- | Function-indexed predicate over @[Bool] %U -> [Bool]@ for transport tests.
newtype ListProp (f :: [Bool] %U -> [Bool]) = MkListProp {unListProp :: Int}
    deriving (Eq, Show)

-- | Cyclic permutation on 'Color' (verified total).
flipColor :: Color -> Color
flipColor R = G
flipColor G = B
flipColor B = R

-- | Inverse cyclic permutation on 'Color' (verified total).
unflipColor :: Color -> Color
unflipColor R = B
unflipColor G = R
unflipColor B = G
