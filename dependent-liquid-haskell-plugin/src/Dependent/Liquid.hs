{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}

{- |
Module      : Dependent.Liquid
Description : Liquid Haskell PLE, SMT, and refinement bridge for Dependent Haskell
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Combinators for discharging Dependent Haskell propositional equalities
('liquid', 'liquidRefl', 'checkLiquid'), importing verified Liquid Haskell
@{\-\@ ... \@-\}@ lemmas ('byLiquid', 'checkByLiquid', 'liquidAssume'),
working with first-class refinement subset types ('Refined', 'refine',
'unrefine', 'withRefined'), chaining strict @:~:@ hints ('(&:)'),
and transporting indexed types ('castLiquid', 'usingLiquid') under
@-fplugin=Dependent.Plugin.Liquid@.
-}
module Dependent.Liquid (
    -- * Direct PLE + SMT equality witnesses
    LiquidEq (..),
    liquid,
    liquidRefl,
    checkLiquid,

    -- * Importing Liquid Haskell @{-@ ... @-}@ proofs and assumptions
    Proof,
    LiquidProof (..),
    byLiquid,
    checkByLiquid,
    LiquidAssume (..),
    liquidAssume,

    -- * First-class refinement subset types (@{v : a | p v}@)
    Refined (..),
    refine,
    checkRefine,
    refineBy,
    unrefine,
    withRefined,

    -- * Strict lemma chaining and indexed transport
    (&:),
    castLiquid,
    usingLiquid,

    -- * Solver configuration
    LiquidConfig (..),
    DefaultLiquidConfig,
    defaultLiquidConfig,
    setPleFuel,
    setTimeoutMs,
) where

import Data.Kind (Constraint, Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (M, U)

import Dependent.Liquid.Internal (
    DefaultLiquidConfig,
    LiquidConfig (..),
    Proof,
    defaultLiquidConfig,
    setPleFuel,
    setTimeoutMs,
 )

{- Note [Soundness of the Liquid-to-Dependent proof bridge]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Bridging SMT-backed refinement proofs into System FC nominal coercions
(@lhs ~#N rhs@) requires three soundness invariants:

1. Validity via negated unsatisfiability:
   @Dependent.Plugin.Liquid@ discharges a goal @lhs ~ rhs@ only when Z3 proves
   that @not (lhs == rhs)@ is @unsat@ under the skolemized Given equalities,
   certified algebraic datatype declarations, and terminating PLE equations.
   Solver @sat@, @unknown@, and timeout results never emit a coercion.

2. Totality of reflected functions and imported lemmas:
   Unrestricted recursive equations such as @bad x = bad x + 1@ are inconsistent
   in classical SMT logic. The PLE engine checks structural termination and
   case exhaustiveness before reflecting a recursive function or certifying an
   inductive @{\-\@ ... \@-\}@ 'Proof' lemma. Unverified @{\-\@ assume ... \@-\}@
   specifications are rejected by 'byLiquid' and require explicit 'liquidAssume'.

3. Strictness of Dependent Haskell @:~:@ hints:
   In Haskell, an unevaluated recursive term @bogus :: a :~: b@ may diverge.
   Combinators '(&:) ' and 'usingLiquid' strictly match @Refl@ at runtime before
   introducing @u ~ v@ into the Given context, and @mkUnivCoDeps@ records every
   used Given coercion variable in the emitted @UnivCo@ so GHC's simplifier
   cannot float the coercion above the strict @Refl@ match at @-O1@ or @-O2@.
-}

{- | Explicit SMT + PLE equality constraint parameterized by 'LiquidConfig' and
discharged by @Dependent.Plugin.Liquid@.
-}
type LiquidEq :: forall {k}. LiquidConfig -> k -> k -> Constraint
class LiquidEq cfg lhs rhs where
    -- | Propositional equality witness supplied by @Dependent.Plugin.Liquid@.
    liquidEqWitness :: lhs :~: rhs

{- | Prove @lhs :~: rhs@ via Proof by Logical Evaluation (PLE) and Z3 under the
active default configuration ('defaultLiquidConfig' plus any CLI flags).
See Note [Soundness of the Liquid-to-Dependent proof bridge].
-}
liquid ::
    forall {k} (lhs :: k) (rhs :: k).
    (LiquidEq DefaultLiquidConfig lhs rhs) =>
    lhs :~: rhs
liquid = liquidEqWitness @DefaultLiquidConfig @lhs @rhs

-- | Synonym for 'liquid'.
liquidRefl ::
    forall {k} (lhs :: k) (rhs :: k).
    (LiquidEq DefaultLiquidConfig lhs rhs) =>
    lhs :~: rhs
liquidRefl = liquid

-- | Prove @lhs :~: rhs@ via PLE and Z3 under an explicit 'LiquidConfig'.
checkLiquid ::
    forall {k}.
    forall (cfg :: LiquidConfig) ->
    forall (lhs :: k) (rhs :: k).
    (LiquidEq cfg lhs rhs) =>
    lhs :~: rhs
checkLiquid (type cfg) @lhs @rhs = liquidEqWitness @cfg @lhs @rhs

{- | Constraint importing a verified Liquid Haskell @{\-\@ ... \@-\}@ 'Proof'
expression @prf@ to establish @lhs :~: rhs@.
-}
type LiquidProof :: forall {k}. LiquidConfig -> Proof -> k -> k -> Constraint
class LiquidProof cfg prf lhs rhs where
    -- | Propositional equality witness backed by verified Liquid lemma @prf@.
    liquidProofWitness :: lhs :~: rhs

{- | Import a verified Liquid Haskell 'Proof' call (or '(?)' chain of calls)
into a Dependent Haskell equality witness @lhs :~: rhs@.

Verifies that every referenced @{\-\@ ... \@-\}@ lemma has been certified by
termination checking, PLE, and Z3 (rejecting @assume@ specs), checks any
lemma preconditions in Z3, and proves @lhs ~ rhs@ from the instantiated
postconditions.
See Note [Soundness of the Liquid-to-Dependent proof bridge].
-}
byLiquid ::
    forall {k} (lhs :: k) (rhs :: k).
    forall (prf :: Proof) ->
    (LiquidProof DefaultLiquidConfig prf lhs rhs) =>
    lhs :~: rhs
byLiquid (type prf) = liquidProofWitness @DefaultLiquidConfig @prf @lhs @rhs

-- | Import a verified Liquid Haskell 'Proof' under an explicit 'LiquidConfig'.
checkByLiquid ::
    forall {k}.
    forall (cfg :: LiquidConfig) (prf :: Proof) ->
    forall (lhs :: k) (rhs :: k).
    (LiquidProof cfg prf lhs rhs) =>
    lhs :~: rhs
checkByLiquid (type cfg) (type prf) @lhs @rhs =
    liquidProofWitness @cfg @prf @lhs @rhs

{- | Explicit trust-boundary constraint importing an @{\-\@ assume ... \@-\}@
Liquid specification @prf@ to establish @lhs :~: rhs@.
-}
type LiquidAssume :: forall {k}. LiquidConfig -> Proof -> k -> k -> Constraint
class LiquidAssume cfg prf lhs rhs where
    -- | Propositional equality witness backed by an assumed Liquid specification.
    liquidAssumeWitness :: lhs :~: rhs

{- | Explicitly import an unverified @{\-\@ assume ... \@-\}@ Liquid
specification (checking its refinement preconditions in Z3) to witness
@lhs :~: rhs@.
-}
liquidAssume ::
    forall {k} (lhs :: k) (rhs :: k).
    forall (prf :: Proof) ->
    (LiquidAssume DefaultLiquidConfig prf lhs rhs) =>
    lhs :~: rhs
liquidAssume (type prf) = liquidAssumeWitness @DefaultLiquidConfig @prf @lhs @rhs

{- | First-class refinement subset type corresponding to Liquid Haskell's
@{v : a | p v}@. Pairs a runtime value @x :: a@ with a propositional
witness @p x :~: True@.
-}
data Refined (a :: Type) (p :: a %U -> Bool) where
    Refined ::
        forall (a :: Type) (p :: a %U -> Bool).
        foreach (x :: a) ->
        (p x :~: True) ->
        Refined a p

{- | Construct a 'Refined' value when PLE and Z3 prove @p x ~ True@ in the
current Given context.
-}
refine ::
    forall {a} {p :: a %U -> Bool}.
    foreach (x :: a) ->
    (LiquidEq DefaultLiquidConfig (p x) True) =>
    Refined a p
refine x = Refined x (liquid @(p x) @True)

-- | Construct a 'Refined' value under an explicit 'LiquidConfig'.
checkRefine ::
    forall {a} {p :: a %U -> Bool}.
    forall (cfg :: LiquidConfig) ->
    foreach (x :: a) ->
    (LiquidEq cfg (p x) True) =>
    Refined a p
checkRefine (type cfg) x = Refined x (checkLiquid cfg @(p x) @True)

-- | Construct a 'Refined' value by importing a verified Liquid 'Proof' @prf@.
refineBy ::
    forall {a} {p :: a %U -> Bool}.
    forall (prf :: Proof) ->
    foreach (x :: a) ->
    (LiquidProof DefaultLiquidConfig prf (p x) True) =>
    Refined a p
refineBy (type prf) x = Refined x (byLiquid @(p x) @True prf)

-- | Extract the underlying value @a@ from a 'Refined' subset value.
unrefine :: forall {a} {p :: a %U -> Bool}. Refined a p -> a
unrefine (Refined x _) = x

{- | Unpack a 'Refined' value, bringing both the retained term @x@ and its
refinement fact @p x ~ True@ into scope for the continuation.
-}
withRefined ::
    forall {a} {p :: a %U -> Bool} {r}.
    Refined a p ->
    (foreach (x :: a) -> (p x ~ True) => r) ->
    r
withRefined (Refined x Refl) k = k x

{- | Right-associative lemma chaining operator ('usingLiquid'): evaluates the
equality proof @u :~: v@ on the left first so GHC unifies @u@ and @v@ before
solving the continuation @r@ on the right (for example,
@lemma1 m &: lemma2 n &: liquid@).
See Note [Soundness of the Liquid-to-Dependent proof bridge].
-}
infixr 1 &:

(&:) ::
    forall {k} {u :: k} {v :: k} {r}.
    (u :~: v) ->
    ((u ~ v) => r) ->
    r
Refl &: k = k

{- | Transport a value of a matchable indexed type @p@ along @lhs :~: rhs@.
When @p@ is headed by a generative type constructor such as @Vec a@, GHC
infers @p@, @lhs@, and @rhs@ without explicit @\@@ type applications.
-}
castLiquid ::
    forall {k} {p :: k %M -> Type} {lhs :: k} {rhs :: k}.
    (lhs :~: rhs) ->
    p lhs ->
    p rhs
castLiquid Refl px = px

-- | Bring the nominal equality @lhs ~ rhs@ into scope for a continuation @r@.
usingLiquid ::
    forall {k} {lhs :: k} {rhs :: k} {r}.
    (lhs :~: rhs) ->
    ((lhs ~ rhs) => r) ->
    r
usingLiquid Refl k = k
