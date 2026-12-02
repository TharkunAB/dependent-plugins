{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT -fplugin-opt=Dependent.Plugin.OTT:strict-total #-}

{- | Separate-module client verifying that "Dependent.OTT" and
"Dependent.Plugin.OTT" work across module boundaries with both @typeEvalPlugin@
and @tcPlugin@ under @strict-total@.
-}
module Client (
    clientColorBoxEq,
    clientCoeRegularity,
    clientCoePair,
    clientCoeMaybeJust,
    clientCoeListCons,
    clientCohRefl,
    clientTermCoe,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Prelude (Bool (..), Maybe (..))

import Defs (Box (..), Color (..))
import Dependent.OTT (
    Coe,
    CoeFst,
    CoeListElem,
    CoeMaybeElem,
    CoeSnd,
    HasObsEq,
    ObsEq (..),
    coe,
    cohRefl,
 )

-- | Automatic nested user-ADT reduction via @typeEvalPlugin@ in a separate client.
clientColorBoxEq :: ObsEq (Box Color) ('MkBox 'R 'G) ('MkBox 'R 'G)
clientColorBoxEq = MkObsEq (MkObsEq (), MkObsEq ())

-- | Open regularity: @Coe a a p x ==> x@ for arbitrary polymorphic @a@, @p@, @x@.
clientCoeRegularity ::
    forall (a :: Type) (p :: ObsEq Type a a) (x :: a).
    Coe a a p x :~: x
clientCoeRegularity = Refl

-- | Structural pair coercion via @typeEvalPlugin@.
clientCoePair ::
    forall
        (a1 :: Type)
        (b1 :: Type)
        (a2 :: Type)
        (b2 :: Type)
        (p :: ObsEq Type (a1, b1) (a2, b2))
        (x :: a1)
        (y :: b1).
    Coe (a1, b1) (a2, b2) p '(x, y)
        :~: '(Coe a1 a2 (CoeFst a1 b1 a2 b2 p) x, Coe b1 b2 (CoeSnd a1 b1 a2 b2 p) y)
clientCoePair = Refl

-- | Structural @Maybe@ coercion via @typeEvalPlugin@.
clientCoeMaybeJust ::
    forall (a :: Type) (b :: Type) (p :: ObsEq Type (Maybe a) (Maybe b)) (x :: a).
    Coe (Maybe a) (Maybe b) p ('Just x) :~: 'Just (Coe a b (CoeMaybeElem a b p) x)
clientCoeMaybeJust = Refl

-- | Structural list coercion via @typeEvalPlugin@.
clientCoeListCons ::
    forall (a :: Type) (b :: Type) (p :: ObsEq Type [a] [b]) (x :: a) (xs :: [a]).
    Coe [a] [b] p (x ': xs) :~: (Coe a b (CoeListElem a b p) x ': Coe [a] [b] p xs)
clientCoeListCons = Refl

-- | Coherence on reflexive coercion discharged via @typeEvalPlugin@ regularity.
clientCohRefl ::
    forall (a :: Type) (p :: ObsEq Type a a).
    (HasObsEq a) =>
    foreach (x :: a) ->
    ObsEq a (Coe a a p x) x
clientCohRefl x = cohRefl @a @p x

-- | Term-level 'coe' along reflexive type observational equality.
clientTermCoe :: Bool -> Bool
clientTermCoe = coe (MkObsEq () :: ObsEq Type Bool Bool)
