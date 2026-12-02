{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT -fplugin-opt=Dependent.Plugin.OTT:strict-total #-}

{- | Negative control tests compiled with @-fdefer-type-errors@ so the runner
verifies that every invalid observational equality, mismatched 'Coe' target,
unsupported transport obligation, or unchecked function under @strict-total@
is rejected at typecheck time.
-}
module DeferredNegatives (
    badBoolEq,
    badNotEqId,
    badColorNeq,
    badTypeNeq,
    badCoeTarget,
    badTransportWithoutGiven,
    badStrictTotalUnchecked,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (U)
import Prelude (Bool (..), Ordering)

import Defs (Color (..), Prop)
import Dependent.OTT (Coe, ObsEq (..), funext, id (..), not (..), substObs, withObsEq, (.) (..))
import UncheckedDefs (uncheckedNot (..))

-- | False ground equality: @ObsEq Bool 'True 'False@ reduces to @Void@.
badBoolEq :: ObsEq Bool 'True 'False
badBoolEq = MkObsEq ()

-- | False function equality: @not@ is not observationally equal to @id@.
badNotEqId :: ObsEq (Bool %U -> Bool) not id
badNotEqId = funext go
  where
    go :: foreach (b :: Bool) -> ObsEq Bool (not b) (id b)
    go True = MkObsEq ()
    go False = MkObsEq ()

-- | Distinct user ADT constructors reduce to @Void@ via @typeEvalPlugin@.
badColorNeq :: ObsEq Color 'R 'G
badColorNeq = MkObsEq ()

-- | Distinct generative types reduce to @Void@ via @typeEvalPlugin@.
badTypeNeq :: ObsEq Type Bool Ordering
badTypeNeq = MkObsEq ()

-- | Wrong 'Coe' target: @Coe Bool Bool p 'True@ reduces to @'True@, not @'False@.
badCoeTarget :: forall (p :: ObsEq Type Bool Bool). Coe Bool Bool p 'True :~: 'False
badCoeTarget = Refl

-- | Transport without an in-scope 'ObsEqGiven' witness must be rejected.
badTransportWithoutGiven :: Prop (not . not) -> Prop id
badTransportWithoutGiven = substObs @(Bool %U -> Bool) @Prop @(not . not) @id

-- | Under @strict-total@, transport across an unchecked function must be rejected.
badStrictTotalUnchecked :: Prop (uncheckedNot . uncheckedNot) -> Prop id
badStrictTotalUnchecked px =
    withObsEq pf (substObs @(Bool %U -> Bool) @Prop @(uncheckedNot . uncheckedNot) @id px)
  where
    pf :: ObsEq (Bool %U -> Bool) (uncheckedNot . uncheckedNot) id
    pf = funext go

    go :: foreach (b :: Bool) -> ObsEq Bool ((uncheckedNot . uncheckedNot) b) (id b)
    go True = MkObsEq ()
    go False = MkObsEq ()
