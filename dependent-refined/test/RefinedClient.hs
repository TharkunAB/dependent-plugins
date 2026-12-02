{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined #-}

-- | Positive test suite exercising all four layers of "Dependent.Plugin.Refined".
module RefinedClient (
    -- * Layer 1 + 3: Implicit constraint subtyping and path-sensitive branching
    safeDiv,
    divByPositive,
    safeDivOrZero,
    safeDivChecked,
    caseBoolBranch,

    -- * Layer 1 + 3: First-class Refined containers, weaken, withRefined, bySmt
    posList,
    widenToNonNeg,
    sumPositives,
    divByRefined,
    addCommProof,
    mulDistEq,
    integerNoOverflow,
    intSafeBound,

    -- * Layer 2: Pure typeEvalPlugin predicate algebra (closed by bare Refl)
    andTrueRight,
    andFalseRight,
    andIdem,
    orTrueRight,
    orFalseRight,
    orIdem,
    doubleNot,
    impTrueRight,
    impRefl,
    subRefl,

    -- * Layer 3: Zero-reflect SourceTable + VerdictTotal PLE
    absNonNeg,
    absIdem,
    maxGeLeft,
    maxGeRight,
    intMaxGeLeft,
    plusConcrete,
    plusStepEq,

    -- * Layer 4: Core CHC / Z3 Spacer unannotated recursive loop inference
    countUp,
    countUpFrom,
    sumDown,
) where

import Data.Type.Equality ((:~:) (Refl))
import Defs (Nat (..), intMax, plus (..))
import Dependent.Refined
import GHC.List (List)
import GHC.Matchability (U)
import UncheckedDefs (absVal, maxInt)

-- ---------------------------------------------------------------------------
-- Pillar 1: Constraint-style implicit subtyping + path-sensitive branching
-- ---------------------------------------------------------------------------

-- | Division requiring a non-zero divisor via an implicit 'Valid' constraint.
safeDiv :: Integer -> foreach (y :: Integer) -> (Valid (y ./= 0)) => Integer
safeDiv x y = x `div` y

-- | Implicit refinement subtyping: @Valid (y .> 0)@ entails @Valid (y ./= 0)@.
divByPositive :: Integer -> foreach (y :: Integer) -> (Valid (y .> 0)) => Integer
divByPositive x y = safeDiv x y

-- | Path-sensitive branching via 'decide': the true branch gains @Valid (y .> 0)@.
safeDivOrZero :: Integer -> foreach (y :: Integer) -> Integer
safeDivOrZero x y = decide (y .> 0) (safeDiv x y) 0

-- | Path-sensitive branching using the negated branch @Valid (Not (y .== 0))@.
safeDivChecked :: Integer -> foreach (y :: Integer) -> Integer
safeDivChecked x y = decide (y .== 0) 0 (safeDiv x y)

-- | Native dependent @case@ on a retained @Bool@ variable.
caseBoolBranch :: foreach (b :: Bool) -> Integer -> Integer
caseBoolBranch b x = case b of
    True -> x + 1
    False -> x - 1

-- ---------------------------------------------------------------------------
-- Pillar 2: First-class Refined containers, weaken, withRefined, bySmt
-- ---------------------------------------------------------------------------

-- | First-class list of positive refined integers.
posList :: List (Integer :| (.> 0))
posList = [refine 1, refine 2, refine 42]

-- | Subtyping coercion via @Valid (Sub Integer (.> 0) (.>= 0))@.
widenToNonNeg :: (Integer :| (.> 0)) -> (Integer :| (.>= 0))
widenToNonNeg = weaken

-- | Eliminate a list of refined positive integers.
sumPositives :: List (Integer :| (.> 0)) -> Integer
sumPositives = sum . map unrefine

-- | Eliminate a refined divisor and pass it directly to 'safeDiv'.
divByRefined :: Integer -> (Integer :| (.> 0)) -> Integer
divByRefined x ry = withRefined ry (\y -> safeDiv x y)

-- | Nominal equality on 'Integer' derived from Z3 via 'bySmt'.
addCommProof :: foreach (x :: Integer) -> foreach (y :: Integer) -> (x .+ y) :~: (y .+ x)
addCommProof _ _ = bySmt

-- | Polymorphic equality via 'SmtEq' / 'bySmtEq'.
mulDistEq ::
    foreach (x :: Integer) ->
    foreach (y :: Integer) ->
    foreach (z :: Integer) ->
    (x .* (y .+ z)) :~: ((x .* y) .+ (x .* z))
mulDistEq _ _ _ = bySmtEq

-- | Mathematical 'Integer' cannot overflow: @x > 0 ==> x + 1 > 0@.
integerNoOverflow ::
    foreach (x :: Integer) ->
    (Valid (x .> 0)) =>
    Integer :| (.> 0)
integerNoOverflow x = refine (x .+ 1)

-- | Fixed-width 64-bit 'Int' succeeds when overflow is ruled out by a bound.
intSafeBound ::
    foreach (x :: Int) ->
    (Valid (And (geInt x 0) (ltInt x 100))) =>
    Int :| (\r -> gtInt r 0)
intSafeBound x = refine (addInt x 1)

-- ---------------------------------------------------------------------------
-- Pillar 3: Layer 2 pure typeEvalPlugin predicate algebra (bare Refl)
-- ---------------------------------------------------------------------------

andTrueRight :: forall (p :: Bool). And p 'True :~: p
andTrueRight = Refl

andFalseRight :: forall (p :: Bool). And p 'False :~: 'False
andFalseRight = Refl

andIdem :: forall (p :: Bool). And p p :~: p
andIdem = Refl

orTrueRight :: forall (p :: Bool). Or p 'True :~: 'True
orTrueRight = Refl

orFalseRight :: forall (p :: Bool). Or p 'False :~: p
orFalseRight = Refl

orIdem :: forall (p :: Bool). Or p p :~: p
orIdem = Refl

doubleNot :: forall (p :: Bool). Not (Not p) :~: p
doubleNot = Refl

impTrueRight :: forall (p :: Bool). Imp p 'True :~: 'True
impTrueRight = Refl

impRefl :: forall (p :: Bool). Imp p p :~: 'True
impRefl = Refl

subRefl :: forall a (p :: a %U -> Bool). Sub a p p :~: 'True
subRefl = Refl

-- ---------------------------------------------------------------------------
-- Pillar 4: Zero-reflect SourceTable + VerdictTotal PLE
-- ---------------------------------------------------------------------------

-- | Proves @absVal x >= 0@ directly from GHC's exposed Core unfolding of
-- 'absVal' (zero @reflect@ pragmas).
absNonNeg :: foreach (x :: Integer) -> Integer :| (.>= 0)
absNonNeg x = refine (absVal x)

-- | Proves idempotence @absVal (absVal x) == absVal x@ via bounded PLE.
absIdem :: foreach (x :: Integer) -> (absVal (absVal x) .== absVal x) :~: 'True
absIdem _ = validProof

-- | Proves @maxInt a b >= a@ via exposed Core unfolding PLE.
maxGeLeft :: foreach (a :: Integer) -> foreach (b :: Integer) -> (maxInt a b .>= a) :~: 'True
maxGeLeft _ _ = validProof

-- | Proves @maxInt a b >= b@ via exposed Core unfolding PLE.
maxGeRight :: foreach (a :: Integer) -> foreach (b :: Integer) -> (maxInt a b .>= b) :~: 'True
maxGeRight _ _ = validProof

-- | Proves @intMax a b >= a@ on 64-bit 'Int' (@VerdictTotal@ + exposed Core unfolding).
intMaxGeLeft :: foreach (a :: Int) -> foreach (b :: Int) -> (geInt (intMax a b) a) :~: 'True
intMaxGeLeft _ _ = validProof

-- | Unfolds @SourceTable@ closed family @T:plus@ on concrete Peano numerals.
plusConcrete :: plus (S (S Z)) (S Z) :~: S (S (S Z))
plusConcrete = bySmtEq

-- | Unfolds one @SourceTable@ branch of @T:plus@ on symbolic Peano 'Nat'.
plusStepEq :: foreach (n :: Nat) -> foreach (m :: Nat) -> plus (S n) m :~: S (plus n m)
plusStepEq _ _ = bySmtEq

-- ---------------------------------------------------------------------------
-- Pillar 5: Layer 4 Core CHC / Z3 Spacer unannotated recursive loops
-- ---------------------------------------------------------------------------

-- | Unannotated tail-recursive loop: Spacer synthesizes the inductive
-- invariant @acc >= 0 ==> res >= 0@.
countUp ::
    foreach (n :: Integer) ->
    (Valid (n .>= 0)) =>
    Integer ->
    Integer :| (.>= 0)
countUp n acc0 =
    refineChc (go (if acc0 >= 0 then acc0 else 0) n)
  where
    go acc k =
        if k <= 0
            then acc
            else go (acc + 1) (k - 1)

-- | Relational unannotated loop: Spacer synthesizes @res >= acc@ referencing
-- the enclosing @foreach@ parameter @acc0@.
countUpFrom ::
    foreach (acc0 :: Integer) ->
    Integer ->
    Integer :| (\r -> r .>= acc0)
countUpFrom acc0 n =
    refineChc (go acc0 n)
  where
    go acc k =
        if k <= 0
            then acc
            else go (acc + 1) (k - 1)

-- | Unannotated non-tail-recursive loop: Spacer synthesizes @res >= 0@ for
-- @k + go (k - 1)@.
sumDown ::
    foreach (n :: Integer) ->
    (Valid (n .>= 0)) =>
    Integer :| (.>= 0)
sumDown n =
    refineChc (go n)
  where
    go k =
        if k <= 0
            then 0
            else k + go (k - 1)
