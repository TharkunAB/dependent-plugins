{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors -Wno-unused-imports #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.EqSat #-}

-- | Negative tests verifying that false or unprovable equalities are cleanly
-- rejected without blowing up the e-graph budget.
module DeferredNegatives (
    badPlusSuccZero,
    badDropRight,
    badVecCast,
    badAppendComm,
    badConcreteNeq,
) where

import Data.Type.Equality ((:~:) (Refl))
import Defs (
    Nat (..),
    Vec (..),
    append (..),
    lawAppendAssoc,
    lawAppendNilR,
    lawLengthAppend,
    lawPlusAssoc,
    lawPlusComm,
    lawPlusSuccR,
    lawPlusZeroR,
    plus (..),
 )

badPlusSuccZeroProof :: foreach (m :: Nat) -> plus m (Succ Zero) :~: m
badPlusSuccZeroProof _ = Refl

badPlusSuccZero :: plus Zero (Succ Zero) :~: Zero
badPlusSuccZero = badPlusSuccZeroProof Zero

badDropRightProof :: foreach (m :: Nat) (n :: Nat) -> plus m n :~: m
badDropRightProof _ _ = Refl

badDropRight :: plus Zero (Succ Zero) :~: Zero
badDropRight = badDropRightProof Zero (Succ Zero)

badVecCastProof :: foreach (m :: Nat) (n :: Nat) -> Vec Int (plus m n) -> Vec Int m
badVecCastProof _ _ v = v

badVecCast :: Vec Int Zero
badVecCast = badVecCastProof Zero (Succ Zero) (VCons 1 VNil)

badAppendCommProof :: foreach (xs :: [Nat]) (ys :: [Nat]) -> append xs ys :~: append ys xs
badAppendCommProof _ _ = Refl

badAppendComm :: append (Zero : '[]) (Succ Zero : '[]) :~: append (Succ Zero : '[]) (Zero : '[])
badAppendComm = badAppendCommProof (Zero : []) (Succ Zero : [])

badConcreteNeq :: plus (Succ Zero) Zero :~: Zero
badConcreteNeq = Refl
