{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE Modifiers #-}
{-# OPTIONS_GHC -fwrite-source-equations -fwrite-totality #-}

{- | User-defined datatypes, total functions, and indexed predicates used by
the @dependent-xtt@ test suite.
-}
module Defs (
    Color (..),
    flipColor (..),
    unflipColor (..),
    Prop (..),
    ListProp (..),
    PairProp (..),
    MaybeProp (..),
    ListValProp (..),
) where

import GHC.Matchability (U)
import Prelude (Bool, Eq, Int, Maybe, Show)

-- | User-defined enumeration.
data Color = R | G | B
    deriving (Eq, Show)

-- | Cyclic colour permutation.
flipColor :: Color -> Color
flipColor R = G
flipColor G = B
flipColor B = R

-- | Inverse of 'flipColor'.
unflipColor :: Color -> Color
unflipColor R = B
unflipColor G = R
unflipColor B = G

-- | Indexed property over Boolean endomorphisms.
data Prop (f :: Bool %U -> Bool) = MkProp {unProp :: Int}

-- | Indexed property over Boolean list endomorphisms.
data ListProp (f :: [Bool] %U -> [Bool]) = MkListProp {unListProp :: Int}

-- | Indexed property over Boolean pairs.
data PairProp (p :: (Bool, Bool)) = MkPairProp {unPairProp :: Int}

-- | Indexed property over @Maybe Bool@.
data MaybeProp (m :: Maybe Bool) = MkMaybeProp {unMaybeProp :: Int}

-- | Indexed property over Boolean lists.
data ListValProp (xs :: [Bool]) = MkListValProp {unListValProp :: Int}
