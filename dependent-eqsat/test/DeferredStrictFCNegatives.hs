{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors -Wno-unused-imports #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.EqSat -fplugin-opt=Dependent.Plugin.EqSat:strict-fc #-}

-- | Verifies that @strict-fc@ mode refuses goals that require 'EqSatLaw'
-- (which cannot be lowered to a pure 'UnivCo'-free System FC coercion).
module DeferredStrictFCNegatives (
    badLawUnderStrictFC,
) where

import Data.Type.Equality ((:~:) (Refl))
import Defs (Nat (..), lawPlusComm, plus (..))

badCommStrict :: foreach (m :: Nat) (n :: Nat) -> plus m n :~: plus n m
badCommStrict _ _ = Refl

badLawUnderStrictFC :: plus (Succ Zero) Zero :~: plus Zero (Succ Zero)
badLawUnderStrictFC = badCommStrict (Succ Zero) Zero
