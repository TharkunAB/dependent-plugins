{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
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

import Data.Type.Equality ((:~:) (Refl))
import Prelude (Bool (..), Ordering)

import Defs (Color (..), Prop)
import Dependent.OTT (
    Coe,
    ObsTransport (..),
    funext,
    id (..),
    not (..),
    substObs,
    (.) (..),
    type (:~=:) (..),
 )
import UncheckedDefs (uncheckedNot (..))

-- | False ground equality: @'True :~=: 'False@ reduces to @Void@.
badBoolEq :: 'True :~=: 'False
badBoolEq = MkObsEq ()

-- | False function equality: @not@ is not observationally equal to @id@.
badNotEqId :: not :~=: id
badNotEqId = funext go
  where
    go :: foreach (b :: Bool) -> not b :~=: id b
    go True = MkObsEq ()
    go False = MkObsEq ()

-- | Distinct user ADT constructors reduce to @Void@ via @typeEvalPlugin@.
badColorNeq :: 'R :~=: 'G
badColorNeq = MkObsEq ()

-- | Distinct generative types reduce to @Void@ via @typeEvalPlugin@.
badTypeNeq :: Bool :~=: Ordering
badTypeNeq = MkObsEq ()

-- | Wrong 'Coe' target: @Coe p 'True@ reduces to @'True@, not @'False@.
badCoeTarget :: forall (p :: Bool :~=: Bool). Coe p 'True :~: 'False
badCoeTarget = Refl

-- | Direct 'ObsTransport' without an in-scope 'ObsEqGiven' witness must be rejected.
badTransportWithoutGiven :: Prop (not . not) -> Prop id
badTransportWithoutGiven px = case obsTransportCo @Prop @(not . not) @id of Refl -> px

-- | Under @strict-total@, transport across an unchecked function must be rejected.
badStrictTotalUnchecked :: Prop (uncheckedNot . uncheckedNot) -> Prop id
badStrictTotalUnchecked = substObs pf
  where
    pf :: (uncheckedNot . uncheckedNot) :~=: id
    pf = funext go

    go :: foreach (b :: Bool) -> (uncheckedNot . uncheckedNot) b :~=: id b
    go True = MkObsEq ()
    go False = MkObsEq ()
