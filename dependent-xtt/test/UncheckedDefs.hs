{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# OPTIONS_GHC -fwrite-source-equations #-}

{- | Helper function compiled WITHOUT @-fwrite-totality@ to verify that
@-fplugin-opt=Dependent.Plugin.XTT:strict-total@ rejects transport across
unchecked functions.
-}
module UncheckedDefs (
    uncheckedNot (..),
) where

import Prelude (Bool (..))

-- | Total Boolean negation compiled without totality metadata in its @.hi@ file.
uncheckedNot :: Bool -> Bool
uncheckedNot True = False
uncheckedNot False = True
