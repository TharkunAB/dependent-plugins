{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.EqSat -fplugin-opt=Dependent.Plugin.EqSat:trace #-}

-- | Higher-order binder-aware equality saturation tests powered by
-- "Data.CFTA.SlottedEGraph" (PLDI 2025 Slotted E-Graphs).
module HigherOrderTests (
    hoDepFunAlphaZeroR,
    hoForAllAlphaAssoc,
    hoFunTyEquiv,
) where

import Data.Type.Equality ((:~:) (Refl))
import Defs (
    Nat (..),
    Vec (..),
    lawPlusAssoc,
    lawPlusComm,
    lawPlusZeroR,
    plus (..),
 )

-- | Alpha-equivalence across 'foreach' binders + algebraic law inside the binder body!
hoDepFunAlphaZeroR ::
    (foreach (x :: Nat) -> Vec Int (plus x Zero)) :~: (foreach (y :: Nat) -> Vec Int y)
hoDepFunAlphaZeroR = Refl

-- | Alpha-equivalence across 'forall' binders + associativity inside the binder body!
hoForAllAlphaAssoc ::
    forall (m :: Nat) (n :: Nat).
    (forall (x :: Nat). Vec Int (plus (plus x m) n))
        :~: (forall (z :: Nat). Vec Int (plus z (plus m n)))
hoForAllAlphaAssoc = Refl

-- | Higher-order function type equivalence combining commutativity and associativity.
hoFunTyEquiv ::
    foreach (m :: Nat) (n :: Nat) (k :: Nat) ->
    (Vec Int (plus m n) -> Vec Int (plus (plus m n) k))
        :~: (Vec Int (plus n m) -> Vec Int (plus m (plus n k)))
hoFunTyEquiv _ _ _ = Refl
