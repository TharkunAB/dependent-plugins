{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT -fplugin-opt=Dependent.Plugin.OTT:strict-total #-}

{- | Negative control tests compiled with @-fdefer-type-errors@ verifying:

1. Invalid observational equalities and mismatched 'Coe' targets are rejected.
2. Unchecked functions under @strict-total@ are rejected.
3. __Reflection-free guarantee (not Nuprl/ETT)__: having an observational
   equality @(not . not) :~=: id@ in scope __never__ reflects into GHC's
   judgmental equality @:~:@ / @~#@ or permits implicit transport.
-}
module DeferredNegatives (
    badBoolEq,
    badNotEqId,
    badColorNeq,
    badTypeNeq,
    badCoeTarget,
    badNoOpenRegularity,
    badStrictTotalUnchecked,
    badNoReflectionTerm,
    badNoReflectionType,
    badNoImplicitTransport,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Prelude (Bool (..), Ordering)

import Defs (Color (..), Prop)
import Dependent.OTT (
    Coe,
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

-- | Real OTT does NOT have definitional regularity on an open type variable @a@:
-- @Coe p x :~: x@ for abstract @a :: Type@ MUST be rejected.
badNoOpenRegularity ::
    forall (a :: Type) (p :: a :~=: a) (x :: a).
    Coe p x :~: x
badNoOpenRegularity = Refl

-- | Under @strict-total@, transport across an unchecked function must be rejected.
badStrictTotalUnchecked :: Prop (uncheckedNot . uncheckedNot) -> Prop id
badStrictTotalUnchecked = substObs pf
  where
    pf :: (uncheckedNot . uncheckedNot) :~=: id
    pf = funext go

    go :: foreach (b :: Bool) -> (uncheckedNot . uncheckedNot) b :~=: id b
    go True = MkObsEq ()
    go False = MkObsEq ()

-- | Reflection-free check: an observational equality @(not . not) :~=: id@
-- MUST NOT reflect into judgmental @(not . not) :~: id@.
badNoReflectionTerm :: ((not . not) :~=: id) -> (not . not) :~: id
badNoReflectionTerm _ = Refl

-- | Reflection-free check: an observational equality @(not . not) :~=: id@
-- MUST NOT reflect into judgmental @Prop (not . not) :~: Prop id@.
badNoReflectionType :: ((not . not) :~=: id) -> Prop (not . not) :~: Prop id
badNoReflectionType _ = Refl

-- | Reflection-free check: returning @Prop (not . not)@ directly as @Prop id@
-- without explicit 'substObs' MUST be rejected.
badNoImplicitTransport :: ((not . not) :~=: id) -> Prop (not . not) -> Prop id
badNoImplicitTransport _ px = px
