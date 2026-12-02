{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE PolyKinds #-}

{- | User-facing API for registering machine-checked equational laws and
requesting zero-@UnivCo@ term-level proofs from "Dependent.Plugin.EqSat".

Wrap any proven Dependent Haskell equality lemma in t'EqSatLaw' and bring it
into scope (locally or via module imports) to register it as an equational
rewrite rule for the equality saturation solver:

> lawPlusAssoc :: EqSatLaw (foreach (m :: Nat) (n :: Nat) (k :: Nat) -> plus (plus m n) k :~: plus m (plus n k))
> lawPlusAssoc = EqSatLaw plusAssoc

Then discharge goals either implicitly on bare equalities or constructively
with zero @UnivCo@s via 'eqSat' / 'castEqSat':

> reassocProof :: foreach (n :: Nat) (m :: Nat) (k :: Nat) -> plus n (plus m k) :~: plus (plus k n) m
> reassocProof _ _ _ = eqSat
>
> reassocVec :: foreach (n :: Nat) (m :: Nat) (k :: Nat) -> Vec a (plus n (plus m k)) -> Vec a (plus (plus k n) m)
> reassocVec _ _ _ = castEqSat
-}
module Dependent.EqSat (
    EqSatLaw (..),
    EqSatProof (..),
    eqSat,
    castEqSat,
    eqSatCast,
    usingEqSat,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))

{- | Register a machine-checked Dependent Haskell equational lemma for
"Dependent.Plugin.EqSat". GHC typechecks the wrapped proof term, and standard
Haskell module imports control which law sets are active in a module.
-}
newtype EqSatLaw p = EqSatLaw {unEqSatLaw :: p}

{- | Explicit equality-saturation proof witness. When discharged by
"Dependent.Plugin.EqSat", the plugin synthesizes a genuine Core expression
invoking the underlying t'EqSatLaw' witnesses, 'Refl' pattern matches, and
pure System FC coercions with zero @UnivCo@s.
-}
class EqSatProof (a :: k) (b :: k) where
    eqSatProof :: a :~: b

-- | Request a zero-@UnivCo@ constructive equality proof synthesized by "Dependent.Plugin.EqSat".
eqSat :: forall {k} (a :: k) (b :: k). (EqSatProof a b) => a :~: b
eqSat = eqSatProof

-- | Transport a value along a zero-@UnivCo@ 'EqSatProof' witness.
castEqSat :: forall {k} (f :: k -> Type) (a :: k) (b :: k). (EqSatProof a b) => f a -> f b
castEqSat x = case (eqSatProof :: a :~: b) of Refl -> x

-- | Transport a value along a nominal equality solved implicitly by equality saturation.
eqSatCast :: forall f a b. (a ~ b) => f a -> f b
eqSatCast x = x

-- | Bring an explicit equality proof into scope as a Given for equality saturation.
usingEqSat :: forall a b r. a :~: b -> ((a ~ b) => r) -> r
usingEqSat Refl body = body
