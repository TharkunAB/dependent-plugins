{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined -fdefer-type-errors -Wno-deferred-type-errors #-}

-- | Negative controls verified via @-fdefer-type-errors@ runtime 'TypeError' checks.
module DeferredNegatives (
    negLiteralFail,
    negSubtypingFail,
    negIntOverflow,
    negPartialFun,
) where

import Data.Type.Equality ((:~:))
import Dependent.Refined
import PartialDefs (badRec)

-- | Must FAIL: @-1@ is not @> 0@.
negLiteralFail :: Integer :| (.> 0)
negLiteralFail = refine (-1)

-- | Must FAIL: @y >= 0@ does not entail @y > 0@ (counterexample @y = 0@).
negSubtypingFail :: foreach (y :: Integer) -> (Valid (y .>= 0)) => (y .> 0) :~: 'True
negSubtypingFail _ = validProof

-- | Must FAIL under honest 64-bit @BitVec@: @maxBound :: Int@ overflows on @+ 1@.
negIntOverflow ::
    foreach (x :: Int) ->
    (Valid (gtInt x 0)) =>
    Int :| (\r -> gtInt r 0)
negIntOverflow x = refine (addInt x 1)

-- | Must FAIL even under default @moral@ policy: @badRec@ has @VerdictNotTotal@.
negPartialFun :: foreach (x :: Integer) -> (badRec x .>= 0) :~: 'True
negPartialFun _ = validProof
