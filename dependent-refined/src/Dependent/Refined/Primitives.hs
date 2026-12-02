{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -O1 -fwrite-source-equations -fwrite-totality #-}

{- |
Module      : Dependent.Refined.Primitives
Description : Core refinement types, constraints, and promoted arithmetic primitives
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Internal primitives for "Dependent.Refined" and "Dependent.Plugin.Refined".
-}
module Dependent.Refined.Primitives (
    -- * Refinement types and subset alias
    Refined (..),
    type (:|),

    -- * Verification constraints
    Valid (..),
    SmtEq (..),
    LiquidChc (..),

    -- * Type-level Boolean and predicate algebra
    And,
    Or,
    Not,
    Imp,
    Sub,

    -- * Refinement combinators
    refine,
    unrefine,
    weaken,
    withRefined,
    withVal,
    decide,
    bySmt,
    bySmtEq,
    refineChc,

    -- * Promoted mathematical Integer operators (SMT Int / LIA)
    (.>),
    (.>=),
    (.<),
    (.<=),
    (.==),
    (./=),
    (.+),
    (.-),
    (.*),
    negI,
    absI,

    -- * Promoted fixed-width 64-bit Int operators (SMT BitVec 64)
    gtInt,
    geInt,
    ltInt,
    leInt,
    eqInt,
    neInt,
    addInt,
    subInt,
    mulInt,

    -- * Promoted Natural operators (SMT Int >= 0)
    gtNat,
    geNat,
    ltNat,
    leNat,
    eqNat,
    neNat,
    addNat,
    mulNat,

    -- * Promoted Boolean operators
    notB,
    andB,
    orB,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (U)
import Numeric.Natural (Natural)
import Unsafe.Coerce (unsafeCoerce)
import Prelude (Bool (..), Int, Integer, abs, negate, not, (&&), (*), (+), (-), (/=), (<), (<=), (==), (>), (>=), (||))

{- Note [Refined representation and proof erasure]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Refined a p stores a retained value x :: a together with a zero-bit nominal
equality proof (p x :~: 'True). Pattern matching on MkRefined x Refl brings
the Given equality (p x ~# 'True) into GHC's InertSet automatically, so
downstream Valid obligations can use it without explicit unwrapping lemmas.
At -O1 and -O2, the Refl witness holds only a ZeroBitRep coercion and adds no
runtime payload.
-}

-- | First-class refinement subset type. A value of type @Refined a p@ pairs a
-- runtime value @x :: a@ with a proof that @p x :~: 'True@.
type Refined :: forall (a :: Type) -> (a %U -> Bool) -> Type
data Refined a p where
    MkRefined ::
        forall a (p :: a %U -> Bool).
        foreach (x :: a) ->
        (p x :~: 'True) ->
        Refined a p

-- | Ergonomic infix alias for 'Refined': @Integer :| (.> 0)@.
infixl 2 :|
type (a :| p) = Refined a p

-- | Implicit refinement obligation discharged either natively when @b ~ 'True@
-- or by "Dependent.Plugin.Refined" via Z3 SMT solving.
class Valid (b :: Bool) where
    validProof :: b :~: 'True

instance Valid 'True where
    validProof = Refl

-- | Equality obligation discharged natively by reflexivity or by
-- "Dependent.Plugin.Refined" via Z3 SMT solving.
class SmtEq (x :: k) (y :: k) where
    smtEqProof :: x :~: y

instance SmtEq x x where
    smtEqProof = Refl

-- | Core CHC verification obligation. This class has no user instances;
-- "Dependent.Plugin.Refined" records each obligation during typechecking and
-- verifies the Core body (including unannotated local recursive loops) with
-- Z3 Spacer in the read-only @installCoreToDos@ pass before code generation.
class LiquidChc (a :: Type) (p :: a %U -> Bool) where
    liquidChcToken :: Bool

-- | Type-level Boolean conjunction. Left-ground cases reduce natively;
-- right-ground and idempotent cases reduce via @typeEvalPlugin@.
type family And (a :: Bool) (b :: Bool) :: Bool
type instance And 'True b = b
type instance And 'False _ = 'False

-- | Type-level Boolean disjunction. Left-ground cases reduce natively;
-- right-ground and idempotent cases reduce via @typeEvalPlugin@.
type family Or (a :: Bool) (b :: Bool) :: Bool
type instance Or 'True _ = 'True
type instance Or 'False b = b

-- | Type-level Boolean negation. Double negation @Not (Not p)@ reduces to @p@
-- via @typeEvalPlugin@.
type family Not (a :: Bool) :: Bool
type instance Not 'True = 'False
type instance Not 'False = 'True

-- | Type-level Boolean implication. Reflexive and right-'True' cases reduce
-- to @'True@ via @typeEvalPlugin@.
type family Imp (a :: Bool) (b :: Bool) :: Bool
type instance Imp 'False _ = 'True
type instance Imp 'True b = b

-- | Type-level predicate subtyping @forall x. p x ==> q x@. Reflexive
-- subtyping @Sub a p p@ reduces to @'True@ via @typeEvalPlugin@; general
-- @Valid (Sub a p q)@ obligations are discharged by Z3 in @tcPlugin@.
type family Sub (a :: Type) (p :: a %U -> Bool) (q :: a %U -> Bool) :: Bool

-- | Construct a refined value from a retained value and a 'Valid' proof.
refine ::
    forall a (p :: a %U -> Bool).
    foreach (x :: a) ->
    (Valid (p x)) =>
    Refined a p
refine x = MkRefined x (validProof @(p x))
{-# INLINE refine #-}

-- | Project the underlying runtime value out of a 'Refined' value.
unrefine :: forall a (p :: a %U -> Bool). Refined a p -> a
unrefine (MkRefined x _) = x
{-# INLINE unrefine #-}

-- | Internal sound coercion backed by a verified @Valid (Sub a p q)@ witness.
weakenProof ::
    forall a (p :: a %U -> Bool) (q :: a %U -> Bool).
    (Valid (Sub a p q)) =>
    foreach (x :: a) ->
    (p x :~: 'True) ->
    (q x :~: 'True)
weakenProof _ _ = unsafeCoerce (Refl @'True)
{-# INLINE weakenProof #-}

-- | Weaken a refined value along a verified predicate implication.
weaken ::
    forall a (p :: a %U -> Bool) (q :: a %U -> Bool).
    (Valid (Sub a p q)) =>
    Refined a p ->
    Refined a q
weaken (MkRefined x pf) = MkRefined x (weakenProof @a @p @q x pf)
{-# INLINE weaken #-}

withValidProof :: forall (b :: Bool) r. (b :~: 'True) -> ((Valid b) => r) -> r
withValidProof Refl k = k
{-# INLINE withValidProof #-}

-- | Eliminate a 'Refined' value, exposing its retained value and 'Valid' proof.
withRefined ::
    forall a (p :: a %U -> Bool) r.
    Refined a p ->
    (foreach (x :: a) -> (Valid (p x)) => r) ->
    r
withRefined (MkRefined x pf) k = withValidProof pf (k x)
{-# INLINE withRefined #-}

-- | Bind an ordinary value as a retained @foreach@ binder for refinement checks.
withVal :: forall a r. a -> (foreach (x :: a) -> r) -> r
withVal x k = k x
{-# INLINE withVal #-}

-- | Path-sensitive Boolean branch that introduces @Valid b@ in the true branch
-- and @Valid (Not b)@ in the false branch.
decide ::
    forall r.
    foreach (b :: Bool) ->
    ((Valid b) => r) ->
    ((Valid (Not b)) => r) ->
    r
decide True kt _ = kt
decide False _ kf = kf
{-# INLINE decide #-}

-- | Derive a nominal equality on 'Integer' from a verified @Valid (x .== y)@.
bySmt ::
    forall (x :: Integer) (y :: Integer).
    (Valid (x .== y)) =>
    x :~: y
bySmt = unsafeCoerce (Refl @x)
{-# INLINE bySmt #-}

-- | Derive a polymorphic nominal equality from a verified 'SmtEq' constraint.
bySmtEq :: forall k (x :: k) (y :: k). (SmtEq x y) => x :~: y
bySmtEq = smtEqProof @k @x @y
{-# INLINE bySmtEq #-}

-- | Wrap an expression whose refinement postcondition is verified by the
-- read-only Core CHC / Z3 Spacer pass (for example, an unannotated local
-- recursive loop). Inlined only in phase 0 so the Core CHC pass observes every
-- call site before simplification removes it.
refineChc ::
    forall a (p :: a %U -> Bool).
    (LiquidChc a p) =>
    a ->
    Refined a p
refineChc x =
    case liquidChcToken @a @p of
        _ -> MkRefined x (unsafeCoerce (Refl @'True))
{-# INLINE [0] refineChc #-}

-- ---------------------------------------------------------------------------
-- Promoted mathematical Integer operators (SMT Int / LIA)
-- ---------------------------------------------------------------------------

infix 4 .>, .>=, .<, .<=, .==, ./=
infixl 6 .+, .-
infixl 7 .*

-- | Greater-than comparison on mathematical 'Integer' (SMT @>@ on @Int@).
(.>) :: Integer -> Integer -> Bool
(.>) = (>)
{-# INLINE (.>) #-}

-- | Greater-or-equal comparison on mathematical 'Integer' (SMT @>=@ on @Int@).
(.>=) :: Integer -> Integer -> Bool
(.>=) = (>=)
{-# INLINE (.>=) #-}

-- | Less-than comparison on mathematical 'Integer' (SMT @<@ on @Int@).
(.<) :: Integer -> Integer -> Bool
(.<) = (<)
{-# INLINE (.<) #-}

-- | Less-or-equal comparison on mathematical 'Integer' (SMT @<=@ on @Int@).
(.<=) :: Integer -> Integer -> Bool
(.<=) = (<=)
{-# INLINE (.<=) #-}

-- | Equality comparison on mathematical 'Integer' (SMT @=@ on @Int@).
(.==) :: Integer -> Integer -> Bool
(.==) = (==)
{-# INLINE (.==) #-}

-- | Inequality comparison on mathematical 'Integer' (SMT @distinct@ on @Int@).
(./=) :: Integer -> Integer -> Bool
(./=) = (/=)
{-# INLINE (./=) #-}

-- | Addition on mathematical 'Integer' (SMT @+@ on @Int@).
(.+) :: Integer -> Integer -> Integer
(.+) = (+)
{-# INLINE (.+) #-}

-- | Subtraction on mathematical 'Integer' (SMT @-@ on @Int@).
(.-) :: Integer -> Integer -> Integer
(.-) = (-)
{-# INLINE (.-) #-}

-- | Multiplication on mathematical 'Integer' (SMT @*@ on @Int@).
(.*) :: Integer -> Integer -> Integer
(.*) = (*)
{-# INLINE (.*) #-}

-- | Unary negation on mathematical 'Integer' (SMT @-@ on @Int@).
negI :: Integer -> Integer
negI = negate
{-# INLINE negI #-}

-- | Absolute value on mathematical 'Integer' (SMT @ite (>= x 0) x (- x)@).
absI :: Integer -> Integer
absI = abs
{-# INLINE absI #-}

-- ---------------------------------------------------------------------------
-- Promoted fixed-width 64-bit Int operators (SMT (_ BitVec 64))
-- ---------------------------------------------------------------------------

-- | Signed greater-than on 64-bit 'Int' (SMT @bvsgt@).
gtInt :: Int -> Int -> Bool
gtInt = (>)
{-# INLINE gtInt #-}

-- | Signed greater-or-equal on 64-bit 'Int' (SMT @bvsge@).
geInt :: Int -> Int -> Bool
geInt = (>=)
{-# INLINE geInt #-}

-- | Signed less-than on 64-bit 'Int' (SMT @bvslt@).
ltInt :: Int -> Int -> Bool
ltInt = (<)
{-# INLINE ltInt #-}

-- | Signed less-or-equal on 64-bit 'Int' (SMT @bvsle@).
leInt :: Int -> Int -> Bool
leInt = (<=)
{-# INLINE leInt #-}

-- | Equality on 64-bit 'Int' (SMT @=@ on @(_ BitVec 64)@).
eqInt :: Int -> Int -> Bool
eqInt = (==)
{-# INLINE eqInt #-}

-- | Inequality on 64-bit 'Int' (SMT @distinct@ on @(_ BitVec 64)@).
neInt :: Int -> Int -> Bool
neInt = (/=)
{-# INLINE neInt #-}

-- | Wrapping 64-bit 'Int' addition (SMT @bvadd@).
addInt :: Int -> Int -> Int
addInt = (+)
{-# INLINE addInt #-}

-- | Wrapping 64-bit 'Int' subtraction (SMT @bvsub@).
subInt :: Int -> Int -> Int
subInt = (-)
{-# INLINE subInt #-}

-- | Wrapping 64-bit 'Int' multiplication (SMT @bvmul@).
mulInt :: Int -> Int -> Int
mulInt = (*)
{-# INLINE mulInt #-}

-- ---------------------------------------------------------------------------
-- Promoted Natural operators (SMT Int with >= 0 invariant)
-- ---------------------------------------------------------------------------

-- | Greater-than on 'Natural'.
gtNat :: Natural -> Natural -> Bool
gtNat = (>)
{-# INLINE gtNat #-}

-- | Greater-or-equal on 'Natural'.
geNat :: Natural -> Natural -> Bool
geNat = (>=)
{-# INLINE geNat #-}

-- | Less-than on 'Natural'.
ltNat :: Natural -> Natural -> Bool
ltNat = (<)
{-# INLINE ltNat #-}

-- | Less-or-equal on 'Natural'.
leNat :: Natural -> Natural -> Bool
leNat = (<=)
{-# INLINE leNat #-}

-- | Equality on 'Natural'.
eqNat :: Natural -> Natural -> Bool
eqNat = (==)
{-# INLINE eqNat #-}

-- | Inequality on 'Natural'.
neNat :: Natural -> Natural -> Bool
neNat = (/=)
{-# INLINE neNat #-}

-- | Addition on 'Natural'.
addNat :: Natural -> Natural -> Natural
addNat = (+)
{-# INLINE addNat #-}

-- | Multiplication on 'Natural'.
mulNat :: Natural -> Natural -> Natural
mulNat = (*)
{-# INLINE mulNat #-}

-- ---------------------------------------------------------------------------
-- Promoted Boolean operators
-- ---------------------------------------------------------------------------

-- | Boolean negation.
notB :: Bool -> Bool
notB = not
{-# INLINE notB #-}

-- | Boolean conjunction.
andB :: Bool -> Bool -> Bool
andB = (&&)
{-# INLINE andB #-}

-- | Boolean disjunction.
orB :: Bool -> Bool -> Bool
orB = (||)
{-# INLINE orB #-}
