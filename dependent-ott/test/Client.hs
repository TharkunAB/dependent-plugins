{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT -fplugin-opt=Dependent.Plugin.OTT:strict-total #-}

{- | Separate-module client verifying that "Dependent.Plugin.OTT"'s
@typeEvalPlugin@ and @tcPlugin@ work across module boundaries with inferred
kinds, structural 'Coe' rules (including @Either@), heterogeneous coherence,
and reflection-free term coercions.
-}
module Client (
    clientColorBoxEq,
    clientCoeRegularity,
    clientCoePair,
    clientCoeMaybeJust,
    clientCoeListCons,
    clientCoeEitherLeft,
    clientCoeEitherRight,
    clientCohRefl,
    clientHeqRefl,
    clientTermCoe,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Prelude (Bool, Either (..), Maybe (..))

import Defs (Box (..), Color (..))
import Dependent.OTT (
    Coe,
    CoeEitherLeft,
    CoeEitherRight,
    CoeFst,
    CoeListElem,
    CoeMaybeElem,
    CoeSnd,
    HEq,
    HasObsEq,
    coe,
    cohRefl,
    heqRefl,
    type (:~=:) (..),
 )

-- | Nested user-ADT '(:~=:)' reduced automatically by @typeEvalPlugin@.
clientColorBoxEq :: 'MkBox 'R 'G :~=: 'MkBox 'R 'G
clientColorBoxEq = MkObsEq (MkObsEq (), MkObsEq ())

-- | Open regularity: @Coe p x ==> x@ for any open type @a@ and proof @p :: a :~=: a@.
clientCoeRegularity ::
    forall (a :: Type) (p :: a :~=: a) (x :: a).
    Coe p x :~: x
clientCoeRegularity = Refl

-- | Pair coercion distributes into component 'Coe' via 'CoeFst' and 'CoeSnd'.
clientCoePair ::
    forall
        (a1 :: Type)
        (b1 :: Type)
        (a2 :: Type)
        (b2 :: Type)
        (p :: (a1, b1) :~=: (a2, b2))
        (x :: a1)
        (y :: b1).
    Coe p '(x, y) :~: '(Coe (CoeFst p) x, Coe (CoeSnd p) y)
clientCoePair = Refl

-- | Structural 'Coe' on @Maybe@ pushes coercion inside @'Just@.
clientCoeMaybeJust ::
    forall (a :: Type) (b :: Type) (p :: Maybe a :~=: Maybe b) (x :: a).
    Coe p ('Just x) :~: 'Just (Coe (CoeMaybeElem p) x)
clientCoeMaybeJust = Refl

-- | Structural 'Coe' on lists pushes coercion onto head and tail.
clientCoeListCons ::
    forall (a :: Type) (b :: Type) (p :: [a] :~=: [b]) (x :: a) (xs :: [a]).
    Coe p (x ': xs) :~: (Coe (CoeListElem p) x ': Coe p xs)
clientCoeListCons = Refl

-- | Structural 'Coe' on @Either@ pushes coercion inside @'Left@.
clientCoeEitherLeft ::
    forall
        (a1 :: Type)
        (b1 :: Type)
        (a2 :: Type)
        (b2 :: Type)
        (p :: Either a1 b1 :~=: Either a2 b2)
        (x :: a1).
    Coe p ('Left x) :~: 'Left (Coe (CoeEitherLeft p) x)
clientCoeEitherLeft = Refl

-- | Structural 'Coe' on @Either@ pushes coercion inside @'Right@.
clientCoeEitherRight ::
    forall
        (a1 :: Type)
        (b1 :: Type)
        (a2 :: Type)
        (b2 :: Type)
        (p :: Either a1 b1 :~=: Either a2 b2)
        (y :: b1).
    Coe p ('Right y) :~: 'Right (Coe (CoeEitherRight p) y)
clientCoeEitherRight = Refl

-- | Coherence of reflexive coercion: @Coe p x :~=: x@ for any open @a@.
clientCohRefl ::
    forall (a :: Type) (p :: a :~=: a).
    (HasObsEq a) =>
    foreach (x :: a) ->
    Coe p x :~=: x
clientCohRefl x = cohRefl x

-- | Reflexive heterogeneous observational equality via 'Coe' regularity.
clientHeqRefl ::
    forall (a :: Type) (p :: a :~=: a).
    (HasObsEq a) =>
    foreach (x :: a) ->
    HEq x (Coe p x)
clientHeqRefl x = heqRefl @p x

-- | Reflection-free term-level 'coe' along @Bool :~=: Bool@.
clientTermCoe :: Bool -> Bool
clientTermCoe = coe (MkObsEq () :: Bool :~=: Bool)
