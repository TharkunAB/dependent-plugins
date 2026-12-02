{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT -fplugin-opt=Dependent.Plugin.OTT:strict-total #-}

{- | Separate-module client verifying that "Dependent.Plugin.OTT"'s
@typeEvalPlugin@ and @tcPlugin@ work across module boundaries with inferred
kinds and zero manual type applications.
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
import Prelude (Bool, Maybe (..))

import Defs (Box (..), Color (..))
import Dependent.OTT (
    Coe,
    CoeFst,
    CoeListElem,
    CoeMaybeElem,
    CoeSnd,
    HasObsEq,
    coe,
    cohRefl,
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

-- | Coherence of reflexive coercion: @Coe p x :~=: x@ for any open @a@.
clientCohRefl ::
    forall (a :: Type) (p :: a :~=: a).
    (HasObsEq a) =>
    foreach (x :: a) ->
    Coe p x :~=: x
clientCohRefl x = cohRefl x

-- | Term-level 'coe' along @Bool :~=: Bool@ with zero type applications.
clientTermCoe :: Bool -> Bool
clientTermCoe = coe (MkObsEq () :: Bool :~=: Bool)
