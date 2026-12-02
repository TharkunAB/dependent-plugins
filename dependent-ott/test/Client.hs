{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT -fplugin-opt=Dependent.Plugin.OTT:strict-total #-}

{- | Separate-module client verifying that "Dependent.Plugin.OTT"'s
@typeEvalPlugin@ and @tcPlugin@ work across module boundaries with inferred
kinds, canonical ground 'Coe', structural 'Coe' rules (Pair/Maybe/List/Either),
heterogeneous coherence, and reflection-free term coercions.
-}
module Client (
    clientColorBoxEq,
    clientCoeGroundBool,
    clientCoeGroundNat,
    clientCoePair,
    clientCoeMaybeJust,
    clientCoeListCons,
    clientCoeEitherLeft,
    clientCoeEitherRight,
    clientCohReflBool,
    clientHeqReflBool,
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
    Nat,
    coe,
    cohRefl,
    heqRefl,
    type (:~=:) (..),
 )

-- | Nested user-ADT '(:~=:)' reduced automatically by @typeEvalPlugin@.
clientColorBoxEq :: 'MkBox 'R 'G :~=: 'MkBox 'R 'G
clientColorBoxEq = MkObsEq (MkObsEq (), MkObsEq ())

-- | Canonical ground coercion on @Bool@: @Coe p x ==> x@.
clientCoeGroundBool ::
    forall (p :: Bool :~=: Bool) (x :: Bool).
    Coe p x :~: x
clientCoeGroundBool = Refl

-- | Canonical ground coercion on @Nat@: @Coe p n ==> n@.
clientCoeGroundNat ::
    forall (p :: Nat :~=: Nat) (n :: Nat).
    Coe p n :~: n
clientCoeGroundNat = Refl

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

-- | Coherence of reflexive ground coercion on @Bool@: @Coe p x :~=: x@.
clientCohReflBool ::
    forall (p :: Bool :~=: Bool).
    foreach (x :: Bool) ->
    Coe p x :~=: x
clientCohReflBool x = cohRefl x

-- | Reflexive heterogeneous observational equality on canonical @Bool@.
clientHeqReflBool ::
    forall (p :: Bool :~=: Bool).
    foreach (x :: Bool) ->
    HEq x (Coe p x)
clientHeqReflBool x = heqRefl @p x

-- | Reflection-free term-level 'coe' along @Bool :~=: Bool@.
clientTermCoe :: Bool -> Bool
clientTermCoe = coe (MkObsEq () :: Bool :~=: Bool)
