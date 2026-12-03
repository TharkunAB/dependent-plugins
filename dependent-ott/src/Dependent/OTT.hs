{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -fwrite-source-equations -fwrite-totality #-}

{- |
Module      : Dependent.OTT
Description : Reflection-free Observational Type Theory (OTT) library for Dependent Haskell
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Reflection-free Observational Type Theory (OTT) for Dependent Haskell
(@-XDependentTypes@), following Altenkirch, McBride, and Swierstra (2007) and
Pujet and Tabareau (2022).

The primary observational equality type is the poly-kinded infix operator
'(:~=:)' (also aliased as 'ObsEq'), which infers the carrier type @a@
automatically:

@
notNotId :: (not . not) :~=: id
notNotId = funext go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~=: id b
    go True  = MkObsEq ()
    go False = MkObsEq ()

transportProp :: Prop (not . not) -> Prop id
transportProp = substObs notNotId
@

= Reflection-free design (not Nuprl/ETT)

Unlike Extensional Type Theory (Nuprl/ETT), @dependent-ott@ never reflects
@x :~=: y@ into GHC's judgmental equality @~#@ or @(:~:)@:

* Having @notNotId :: (not . not) :~=: id@ in scope does __not__ make
  @(not . not) ~# id@ or @Prop (not . not) ~# Prop id@ hold.
* Transport ('substObs', 'substObsSym') and coercion ('coe', 'castObs',
  'coePair', 'coeMaybe', 'coeList', 'coeEither', 'coeFun') are always explicit
  term-level eliminators taking a proof value.
* Companion plugin "Dependent.Plugin.OTT" installs:

  1. A GHC @typeEvalPlugin@ hook evaluating stuck 'ObsEqRep' on arbitrary user
     ADTs and @ObsEqRep Type@, plus type-level 'Coe' on canonical ground types
     (@Bool@, @Nat@, etc. — never open type variables) and structural rules on
     pairs, @Maybe@, lists, and @Either@.
  2. A GHC @tcPlugin@ hook restricted to @SProp@-like proof irrelevance across
     the closed @ObsProp@ fragment ('obsUip' and bare @[W] p ~# q@ on
     @x :~=: y@, @ObsEqRep@, @()@, @Void@, @ObsProp@ tuples, and functions
     returning @ObsProp@) and totality-gated explicit term-level
     @Representational@ eliminators ('ObsCoe', 'ObsTransport') that deeply
     force structural proof witnesses.

= POPL 2006 moral contract

Haskell allows non-termination and strictness observation (@seq undefined ()@
versus @seq (\\x -> undefined) ()@). Following Danielsson, Hughes, Jansson,
and Gibbons (/Fast and Loose Reasoning is Morally Correct/, POPL 2006):

* Function observational equality @(f :: a %U -> b) :~=: g@ asserts pointwise
  agreement on total, finite inputs (@foreach (x :: a) -> f x :~=: g x@) and
  abstracts over @seq@ observation of @undefined@ versus @\\x -> undefined@.
* Automatic reductions and term-level coercions emitted by
  "Dependent.Plugin.OTT" are gated by GHC totality metadata
  ('GHC.Types.Totality.VerdictTotal') via @tec_lookup_totality@ and
  @totalityInfo@.
* The plugin always rejects @VerdictNotTotal@. The default @moral@ policy
  accepts unverified functions, including @VerdictUnknown@. This also lets
  @Prelude@ functions such as @not@, @(.)@, and @id@ work directly.
  @-fplugin-opt=Dependent.Plugin.OTT:strict-total@ rejects @VerdictUnknown@
  and requires @VerdictTotal@ for imported functions. The @allow-assuming@
  option also permits @VerdictTotalAssuming@.
* Pure library combinators ('funext', 'happly', 'HasObsEq', 'ObsIso',
  'coePair', 'coeMaybe', 'coeList', 'coeEither', 'coeFun', 'HEq') use zero
  @unsafeCoerce@.
-}
module Dependent.OTT (
    -- * Observational equality operator, aliases, and representation family
    type (:~=:) (..),
    ObsEq,
    ObsEqOf,
    ObsEqRep,
    Nat (..),
    Void,
    absurd,

    -- * Function extensionality
    funext,
    happly,

    -- * Type-level coercion and structural projections
    Coe,
    CoeFst,
    CoeSnd,
    CoeMaybeElem,
    CoeListElem,
    CoeEitherLeft,
    CoeEitherRight,

    -- * Equivalence relation (refl, sym, trans) and heterogeneous coherence
    HasObsEq (..),
    obsFromEq,
    cohRefl,
    HEq (..),
    heqRefl,
    cohHEq,

    -- * Observational isomorphisms
    ObsIso (..),
    obsIsoRefl,
    obsIsoSym,

    -- * Certified total combinators (for @strict-total@ proofs)
    id (..),
    (.) (..),
    not (..),
    map (..),
    append (..),
    shunt (..),
    reverse (..),

    -- * Reflection-free explicit term-level coercion, transport, and SProp UIP
    ObsCoe (..),
    coe,
    castObs,
    coePair,
    coeMaybe,
    coeList,
    coeEither,
    coeFun,
    ObsTransport (..),
    substObs,
    substObsSym,
    ObsUip (..),
    obsUip,
) where

import Data.Kind (Constraint, Type)
import Data.Type.Equality ((:~:) (Refl), type (~))
import Data.Void (Void, absurd)
import Dependent.OTT.Primitives (
    append (..),
    id (..),
    map (..),
    not (..),
    reverse (..),
    shunt (..),
    (.) (..),
 )
import GHC.Matchability (U)
import Prelude (Bool (..), Either (..), Eq, Maybe (..), Ord, Ordering (..), Show)

{- Note [Injective (:~=:) wrapper over open ObsEqRep]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
An open type family @ObsEqRep a x y@ is not injective: both
@ObsEqRep Bool 'True 'True@ and @ObsEqRep Bool 'False 'False@ reduce to @()@.
Wrapping it in a zero-cost poly-kinded newtype

  type (:~=:) :: forall {a :: Type}. a -> a -> Type
  newtype (x :: a) :~=: (y :: a) = MkObsEq { unObsEq :: ObsEqRep a x y }

restores injectivity in @a@, @x@, and @y@ while inferring the carrier type @a@
automatically so users write @(not . not) :~=: id@ without repeating
@Bool %U -> Bool@.

Built-in base-type and function equations live as ordinary @type instance@
declarations on 'ObsEqRep' so they reduce even inside retained @foreach@
binders and without loading "Dependent.Plugin.OTT". Arbitrary user-defined
algebraic datatypes, @ObsEqRep Type@, and type-level 'Coe' computation are
reduced by "Dependent.Plugin.OTT"'s @typeEvalPlugin@ hook whenever no native
@type instance@ matches.
-}

-- | Open type family computing the structural observational equality witness type.
type ObsEqRep :: forall (a :: Type) -> a -> a -> Type
type family ObsEqRep a x y

infix 4 :~=:

{- | Poly-kinded infix observational equality operator with inferred carrier
type @a@. Zero-cost injective wrapper around 'ObsEqRep'.
-}
type (:~=:) :: forall {a :: Type}. a -> a -> Type
newtype (x :: a) :~=: (y :: a) = MkObsEq
    { unObsEq :: ObsEqRep a x y
    }

-- | Prefix/backtick alias for '(:~=:)' with inferred carrier type @a@.
type ObsEq :: forall {a :: Type}. a -> a -> Type
type ObsEq = (:~=:)

-- | Explicit-carrier alias for '(:~=:)' when supplying @a@ visibly is desired.
type ObsEqOf :: forall (a :: Type) -> a -> a -> Type
type ObsEqOf a x y = (x :: a) :~=: (y :: a)

-- | Peano natural numbers with built-in structural 'ObsEqRep' instances.
data Nat = Zero | Succ Nat
    deriving (Eq, Ord, Show)

-- ---------------------------------------------------------------------------
-- Built-in structural ObsEqRep instances
-- ---------------------------------------------------------------------------

type instance ObsEqRep () '() '() = ()

type instance ObsEqRep Void _ _ = ()

type instance ObsEqRep Bool 'True 'True = ()
type instance ObsEqRep Bool 'False 'False = ()
type instance ObsEqRep Bool 'True 'False = Void
type instance ObsEqRep Bool 'False 'True = Void

type instance ObsEqRep Ordering 'LT 'LT = ()
type instance ObsEqRep Ordering 'EQ 'EQ = ()
type instance ObsEqRep Ordering 'GT 'GT = ()
type instance ObsEqRep Ordering 'LT 'EQ = Void
type instance ObsEqRep Ordering 'LT 'GT = Void
type instance ObsEqRep Ordering 'EQ 'LT = Void
type instance ObsEqRep Ordering 'EQ 'GT = Void
type instance ObsEqRep Ordering 'GT 'LT = Void
type instance ObsEqRep Ordering 'GT 'EQ = Void

type instance ObsEqRep Nat 'Zero 'Zero = ()
type instance ObsEqRep Nat ('Succ m) ('Succ n) = m :~=: n
type instance ObsEqRep Nat 'Zero ('Succ _) = Void
type instance ObsEqRep Nat ('Succ _) 'Zero = Void

type instance ObsEqRep (a, b) '(x1, y1) '(x2, y2) = (x1 :~=: x2, y1 :~=: y2)

type instance ObsEqRep [a] '[] '[] = ()
type instance ObsEqRep [a] (x ': xs) (y ': ys) = (x :~=: y, xs :~=: ys)
type instance ObsEqRep [a] '[] (_ ': _) = Void
type instance ObsEqRep [a] (_ ': _) '[] = Void

type instance ObsEqRep (Maybe a) 'Nothing 'Nothing = ()
type instance ObsEqRep (Maybe a) ('Just x) ('Just y) = x :~=: y
type instance ObsEqRep (Maybe a) 'Nothing ('Just _) = Void
type instance ObsEqRep (Maybe a) ('Just _) 'Nothing = Void

type instance ObsEqRep (Either a b) ('Left x) ('Left y) = x :~=: y
type instance ObsEqRep (Either a b) ('Right x) ('Right y) = x :~=: y
type instance ObsEqRep (Either a b) ('Left _) ('Right _) = Void
type instance ObsEqRep (Either a b) ('Right _) ('Left _) = Void

-- | Function equality is pointwise observational equality on all inputs.
type instance ObsEqRep (a %U -> b) f g = foreach (x :: a) -> (f x :~=: g x)

-- ---------------------------------------------------------------------------
-- Function extensionality
-- ---------------------------------------------------------------------------

{- | Function extensionality: pointwise observational equality yields function
observational equality definitionally, with zero runtime cost.
-}
funext ::
    forall {a :: Type} {b :: Type} {f :: a %U -> b} {g :: a %U -> b}.
    (foreach (x :: a) -> f x :~=: g x) ->
    f :~=: g
funext h = MkObsEq h

-- | Inverse of 'funext': apply an observational function equality to an input.
happly ::
    forall {a :: Type} {b :: Type} {f :: a %U -> b} {g :: a %U -> b}.
    (f :~=: g) ->
    foreach (x :: a) ->
    f x :~=: g x
happly (MkObsEq h) = h

-- ---------------------------------------------------------------------------
-- Type-level OTT coercion computation (reduced by Dependent.Plugin.OTT)
-- ---------------------------------------------------------------------------

{- | Type-level OTT coercion from type @a@ to type @b@ along a proof
@p :: a :~=: b@, with @a@ and @b@ inferred from @p@.

"Dependent.Plugin.OTT" evaluates 'Coe' through GHC's @typeEvalPlugin@ hook:

* Regularity: @Coe p x ==> x@ for any open type @a@ and proof @p :: a :~=: a@.
* Pairs: @Coe p '(x, y) ==> '(Coe (CoeFst p) x, Coe (CoeSnd p) y)@.
* Containers: structural reduction on @Maybe@ (@'Nothing@, @'Just x@), lists
  (@'[]@, @x ': xs@), and @Either@ (@'Left x@, @'Right y@).
-}
type Coe :: forall {a :: Type} {b :: Type}. (a :~=: b) -> a -> b
type family Coe p x

-- | Project the first-component type equality from a pair type equality.
type CoeFst :: forall {a1 :: Type} {b1 :: Type} {a2 :: Type} {b2 :: Type}. ((a1, b1) :~=: (a2, b2)) -> (a1 :~=: a2)
type family CoeFst p

-- | Project the second-component type equality from a pair type equality.
type CoeSnd :: forall {a1 :: Type} {b1 :: Type} {a2 :: Type} {b2 :: Type}. ((a1, b1) :~=: (a2, b2)) -> (b1 :~=: b2)
type family CoeSnd p

-- | Project the element type equality from a 'Maybe' type equality.
type CoeMaybeElem :: forall {a :: Type} {b :: Type}. (Maybe a :~=: Maybe b) -> (a :~=: b)
type family CoeMaybeElem p

-- | Project the element type equality from a list type equality.
type CoeListElem :: forall {a :: Type} {b :: Type}. ([a] :~=: [b]) -> (a :~=: b)
type family CoeListElem p

-- | Project the left-branch type equality from an 'Either' type equality.
type CoeEitherLeft :: forall {a1 :: Type} {b1 :: Type} {a2 :: Type} {b2 :: Type}. (Either a1 b1 :~=: Either a2 b2) -> (a1 :~=: a2)
type family CoeEitherLeft p

-- | Project the right-branch type equality from an 'Either' type equality.
type CoeEitherRight :: forall {a1 :: Type} {b1 :: Type} {a2 :: Type} {b2 :: Type}. (Either a1 b1 :~=: Either a2 b2) -> (b1 :~=: b2)
type family CoeEitherRight p

-- ---------------------------------------------------------------------------
-- Equivalence relation: refl, sym, trans
-- ---------------------------------------------------------------------------

-- | Types whose observational equality forms a constructive equivalence relation.
class HasObsEq (a :: Type) where
    -- | Reflexivity of observational equality.
    obsRefl :: foreach (x :: a) -> x :~=: x

    -- | Symmetry of observational equality.
    obsSym :: foreach (x :: a) (y :: a) -> (x :~=: y) -> (y :~=: x)

    -- | Transitivity of observational equality.
    obsTrans :: foreach (x :: a) (y :: a) (z :: a) -> (x :~=: y) -> (y :~=: z) -> (x :~=: z)

instance HasObsEq () where
    obsRefl () = MkObsEq ()
    obsSym () () (MkObsEq ()) = MkObsEq ()
    obsTrans () () () (MkObsEq ()) (MkObsEq ()) = MkObsEq ()

instance HasObsEq Void where
    obsRefl v = case v of {}
    obsSym v _ _ = case v of {}
    obsTrans v _ _ _ _ = case v of {}

instance HasObsEq Bool where
    obsRefl True = MkObsEq ()
    obsRefl False = MkObsEq ()

    obsSym True True (MkObsEq ()) = MkObsEq ()
    obsSym False False (MkObsEq ()) = MkObsEq ()
    obsSym True False (MkObsEq v) = absurd v
    obsSym False True (MkObsEq v) = absurd v

    obsTrans True True True (MkObsEq ()) (MkObsEq ()) = MkObsEq ()
    obsTrans False False False (MkObsEq ()) (MkObsEq ()) = MkObsEq ()
    obsTrans True False _ (MkObsEq v) _ = absurd v
    obsTrans False True _ (MkObsEq v) _ = absurd v
    obsTrans True True False _ (MkObsEq v) = absurd v
    obsTrans False False True _ (MkObsEq v) = absurd v

instance HasObsEq Ordering where
    obsRefl LT = MkObsEq ()
    obsRefl EQ = MkObsEq ()
    obsRefl GT = MkObsEq ()

    obsSym LT LT (MkObsEq ()) = MkObsEq ()
    obsSym EQ EQ (MkObsEq ()) = MkObsEq ()
    obsSym GT GT (MkObsEq ()) = MkObsEq ()
    obsSym LT EQ (MkObsEq v) = absurd v
    obsSym LT GT (MkObsEq v) = absurd v
    obsSym EQ LT (MkObsEq v) = absurd v
    obsSym EQ GT (MkObsEq v) = absurd v
    obsSym GT LT (MkObsEq v) = absurd v
    obsSym GT EQ (MkObsEq v) = absurd v

    obsTrans LT LT LT (MkObsEq ()) (MkObsEq ()) = MkObsEq ()
    obsTrans EQ EQ EQ (MkObsEq ()) (MkObsEq ()) = MkObsEq ()
    obsTrans GT GT GT (MkObsEq ()) (MkObsEq ()) = MkObsEq ()
    obsTrans LT EQ _ (MkObsEq v) _ = absurd v
    obsTrans LT GT _ (MkObsEq v) _ = absurd v
    obsTrans EQ LT _ (MkObsEq v) _ = absurd v
    obsTrans EQ GT _ (MkObsEq v) _ = absurd v
    obsTrans GT LT _ (MkObsEq v) _ = absurd v
    obsTrans GT EQ _ (MkObsEq v) _ = absurd v
    obsTrans LT LT EQ _ (MkObsEq v) = absurd v
    obsTrans LT LT GT _ (MkObsEq v) = absurd v
    obsTrans EQ EQ LT _ (MkObsEq v) = absurd v
    obsTrans EQ EQ GT _ (MkObsEq v) = absurd v
    obsTrans GT GT LT _ (MkObsEq v) = absurd v
    obsTrans GT GT EQ _ (MkObsEq v) = absurd v

instance HasObsEq Nat where
    obsRefl Zero = MkObsEq ()
    obsRefl (Succ n) = MkObsEq (obsRefl n)

    obsSym Zero Zero (MkObsEq ()) = MkObsEq ()
    obsSym (Succ m) (Succ n) (MkObsEq p) = MkObsEq (obsSym m n p)
    obsSym Zero (Succ _) (MkObsEq v) = absurd v
    obsSym (Succ _) Zero (MkObsEq v) = absurd v

    obsTrans Zero Zero Zero (MkObsEq ()) (MkObsEq ()) = MkObsEq ()
    obsTrans (Succ m) (Succ n) (Succ k) (MkObsEq p) (MkObsEq q) = MkObsEq (obsTrans m n k p q)
    obsTrans Zero (Succ _) _ (MkObsEq v) _ = absurd v
    obsTrans (Succ _) Zero _ (MkObsEq v) _ = absurd v
    obsTrans Zero Zero (Succ _) _ (MkObsEq v) = absurd v
    obsTrans (Succ _) (Succ _) Zero _ (MkObsEq v) = absurd v

instance (HasObsEq a, HasObsEq b) => HasObsEq (a, b) where
    obsRefl (x, y) = MkObsEq (obsRefl x, obsRefl y)
    obsSym (x1, y1) (x2, y2) (MkObsEq (px, py)) = MkObsEq (obsSym x1 x2 px, obsSym y1 y2 py)
    obsTrans (x1, y1) (x2, y2) (x3, y3) (MkObsEq (px1, py1)) (MkObsEq (px2, py2)) =
        MkObsEq (obsTrans x1 x2 x3 px1 px2, obsTrans y1 y2 y3 py1 py2)

instance (HasObsEq a) => HasObsEq [a] where
    obsRefl [] = MkObsEq ()
    obsRefl (x : xs) = MkObsEq (obsRefl x, obsRefl xs)

    obsSym [] [] (MkObsEq ()) = MkObsEq ()
    obsSym (x : xs) (y : ys) (MkObsEq (px, pxs)) = MkObsEq (obsSym x y px, obsSym xs ys pxs)
    obsSym [] (_ : _) (MkObsEq v) = absurd v
    obsSym (_ : _) [] (MkObsEq v) = absurd v

    obsTrans [] [] [] (MkObsEq ()) (MkObsEq ()) = MkObsEq ()
    obsTrans (x : xs) (y : ys) (z : zs) (MkObsEq (px1, pxs1)) (MkObsEq (px2, pxs2)) =
        MkObsEq (obsTrans x y z px1 px2, obsTrans xs ys zs pxs1 pxs2)
    obsTrans [] (_ : _) _ (MkObsEq v) _ = absurd v
    obsTrans (_ : _) [] _ (MkObsEq v) _ = absurd v
    obsTrans [] [] (_ : _) _ (MkObsEq v) = absurd v
    obsTrans (_ : _) (_ : _) [] _ (MkObsEq v) = absurd v

instance (HasObsEq a) => HasObsEq (Maybe a) where
    obsRefl Nothing = MkObsEq ()
    obsRefl (Just x) = MkObsEq (obsRefl x)

    obsSym Nothing Nothing (MkObsEq ()) = MkObsEq ()
    obsSym (Just x) (Just y) (MkObsEq p) = MkObsEq (obsSym x y p)
    obsSym Nothing (Just _) (MkObsEq v) = absurd v
    obsSym (Just _) Nothing (MkObsEq v) = absurd v

    obsTrans Nothing Nothing Nothing (MkObsEq ()) (MkObsEq ()) = MkObsEq ()
    obsTrans (Just x) (Just y) (Just z) (MkObsEq p) (MkObsEq q) = MkObsEq (obsTrans x y z p q)
    obsTrans Nothing (Just _) _ (MkObsEq v) _ = absurd v
    obsTrans (Just _) Nothing _ (MkObsEq v) _ = absurd v
    obsTrans Nothing Nothing (Just _) _ (MkObsEq v) = absurd v
    obsTrans (Just _) (Just _) Nothing _ (MkObsEq v) = absurd v

instance (HasObsEq a, HasObsEq b) => HasObsEq (Either a b) where
    obsRefl (Left x) = MkObsEq (obsRefl x)
    obsRefl (Right y) = MkObsEq (obsRefl y)

    obsSym (Left x) (Left y) (MkObsEq p) = MkObsEq (obsSym x y p)
    obsSym (Right x) (Right y) (MkObsEq p) = MkObsEq (obsSym x y p)
    obsSym (Left _) (Right _) (MkObsEq v) = absurd v
    obsSym (Right _) (Left _) (MkObsEq v) = absurd v

    obsTrans (Left x) (Left y) (Left z) (MkObsEq p) (MkObsEq q) = MkObsEq (obsTrans x y z p q)
    obsTrans (Right x) (Right y) (Right z) (MkObsEq p) (MkObsEq q) = MkObsEq (obsTrans x y z p q)
    obsTrans (Left _) (Right _) _ (MkObsEq v) _ = absurd v
    obsTrans (Right _) (Left _) _ (MkObsEq v) _ = absurd v
    obsTrans (Left _) (Left _) (Right _) _ (MkObsEq v) = absurd v
    obsTrans (Right _) (Right _) (Left _) _ (MkObsEq v) = absurd v

instance (HasObsEq b) => HasObsEq (a %U -> b) where
    obsRefl f = funext (\x -> obsRefl (f x))
    obsSym f g h = funext (\x -> obsSym (f x) (g x) (happly h x))
    obsTrans f g h p q = funext (\x -> obsTrans (f x) (g x) (h x) (happly p x) (happly q x))

-- | Convert a propositional equality witness to an observational equality witness.
obsFromEq :: forall {a :: Type}. (HasObsEq a) => foreach (x :: a) (y :: a) -> (x :~: y) -> (x :~=: y)
obsFromEq x _ Refl = obsRefl x

{- | Coherence of reflexive coercion: when @Coe p x@ reduces to @x@ via
"Dependent.Plugin.OTT"'s @typeEvalPlugin@, @cohRefl@ witnesses @Coe p x :~=: x@.
-}
cohRefl ::
    forall {a :: Type} {p :: a :~=: a}.
    (HasObsEq a) =>
    foreach (x :: a) ->
    (Coe p x ~ x) =>
    Coe p x :~=: x
cohRefl x = obsRefl x

{- | Heterogeneous observational equality (OTT @HEq@) relating @x :: a@ and
@y :: b@ via a type equality @p :: a :~=: b@ and homogeneous equality
@Coe p x :~=: y@.
-}
type HEq :: forall {a :: Type} {b :: Type}. a -> b -> Type
data HEq x y where
    MkHEq ::
        forall {a :: Type} {b :: Type} {x :: a} {y :: b} (p :: a :~=: b).
        (Coe p x :~=: y) ->
        HEq x y

-- | Reflexive heterogeneous equality via 'Coe' regularity.
heqRefl ::
    forall {a :: Type} (p :: a :~=: a).
    (HasObsEq a) =>
    foreach (x :: a) ->
    (Coe p x ~ x) =>
    HEq x x
heqRefl x = MkHEq @p (obsRefl x)

-- | Heterogeneous coherence witness relating @x :: a@ and @Coe p x :: b@.
cohHEq ::
    forall {a :: Type} {b :: Type} (p :: a :~=: b) {x :: a}.
    (Coe p x :~=: Coe p x) ->
    HEq x (Coe p x)
cohHEq = MkHEq @p

-- ---------------------------------------------------------------------------
-- Observational isomorphisms
-- ---------------------------------------------------------------------------

{- | Observational isomorphism between @a@ and @b@. The round-trip laws are
function-level observational equalities @(f . g) :~=: id@ and @(g . f) :~=: id@.
-}
data ObsIso a b where
    MkObsIso ::
        foreach (f :: a -> b) ->
        foreach (g :: b -> a) ->
        ((f . g) :~=: id) ->
        ((g . f) :~=: id) ->
        ObsIso a b

-- | Identity observational isomorphism on any 'HasObsEq' type.
obsIsoRefl :: forall a. (HasObsEq a) => ObsIso a a
obsIsoRefl = MkObsIso id id (funext obsRefl) (funext obsRefl)

-- | Invert an observational isomorphism.
obsIsoSym :: forall a b. ObsIso a b -> ObsIso b a
obsIsoSym (MkObsIso f g fg gf) = MkObsIso g f gf fg

-- ---------------------------------------------------------------------------
-- Reflection-free explicit term-level coercion, transport, and SProp UIP
-- ---------------------------------------------------------------------------

{- | Reflection-free term-level OTT coercion constraint discharged by
"Dependent.Plugin.OTT" as an explicit function @(a :~=: b) -> a -> b@ using a
strict @Representational@ cast (never exposing @a :~: b@ or @a ~# b@).
-}
type ObsCoe :: Type -> Type -> Constraint
class ObsCoe a b where
    obsCoeFn :: (a :~=: b) -> a -> b

-- | Coerce a value from @a@ to @b@ along an explicit observational type
-- equality @a :~=: b@. Never reflects @a :~=: b@ into @a ~# b@.
coe :: forall {a :: Type} {b :: Type}. (ObsCoe a b) => (a :~=: b) -> a -> b
coe = obsCoeFn

-- | Alias for 'coe': explicit reflection-free cast along @a :~=: b@.
castObs :: forall {a :: Type} {b :: Type}. (ObsCoe a b) => (a :~=: b) -> a -> b
castObs = obsCoeFn

-- | Pure structural pair coercion computing component-wise on @(a1, b1)@.
coePair ::
    forall {a1 :: Type} {b1 :: Type} {a2 :: Type} {b2 :: Type}.
    (ObsCoe a1 a2, ObsCoe b1 b2) =>
    (a1 :~=: a2) ->
    (b1 :~=: b2) ->
    (a1, b1) ->
    (a2, b2)
coePair pa pb (x, y) = (coe pa x, coe pb y)

-- | Pure structural 'Maybe' coercion computing by pattern match.
coeMaybe ::
    forall {a :: Type} {b :: Type}.
    (ObsCoe a b) =>
    (a :~=: b) ->
    Maybe a ->
    Maybe b
coeMaybe _ Nothing = Nothing
coeMaybe p (Just x) = Just (coe p x)

-- | Pure structural list coercion computing element-wise.
coeList ::
    forall {a :: Type} {b :: Type}.
    (ObsCoe a b) =>
    (a :~=: b) ->
    [a] ->
    [b]
coeList _ [] = []
coeList p (x : xs) = coe p x : coeList p xs

-- | Pure structural 'Either' coercion computing by branch.
coeEither ::
    forall {a1 :: Type} {b1 :: Type} {a2 :: Type} {b2 :: Type}.
    (ObsCoe a1 a2, ObsCoe b1 b2) =>
    (a1 :~=: a2) ->
    (b1 :~=: b2) ->
    Either a1 b1 ->
    Either a2 b2
coeEither pa _ (Left x) = Left (coe pa x)
coeEither _ pb (Right y) = Right (coe pb y)

-- | Pure structural function coercion (contravariant in domain, covariant in codomain).
coeFun ::
    forall {a1 :: Type} {b1 :: Type} {a2 :: Type} {b2 :: Type}.
    (ObsCoe a2 a1, ObsCoe b1 b2) =>
    (a2 :~=: a1) ->
    (b1 :~=: b2) ->
    (a1 -> b1) ->
    (a2 -> b2)
coeFun pa pb f x = coe pb (f (coe pa x))

{- | Reflection-free term-level OTT transport constraint discharged by
"Dependent.Plugin.OTT" as explicit functions @(x :~=: y) -> p x -> p y@ and
@(x :~=: y) -> p y -> p x@ subject to the POPL 2006 totality gate.

Never exposes @p x :~: p y@ or @x ~# y@.
-}
type ObsTransport :: forall {a :: Type}. (a -> Type) -> a -> a -> Constraint
class ObsTransport p x y where
    obsTransportFn :: (x :~=: y) -> p x -> p y
    obsTransportSymFn :: (x :~=: y) -> p y -> p x

-- | Explicitly transport @p x@ to @p y@ along @x :~=: y@ (reflection-free).
substObs ::
    forall {a :: Type} {p :: a -> Type} {x :: a} {y :: a}.
    (ObsTransport p x y) =>
    (x :~=: y) ->
    p x ->
    p y
substObs = obsTransportFn

-- | Explicitly transport @p y@ to @p x@ symmetrically along @x :~=: y@.
substObsSym ::
    forall {a :: Type} {p :: a -> Type} {x :: a} {y :: a}.
    (ObsTransport p x y) =>
    (x :~=: y) ->
    p y ->
    p x
substObsSym = obsTransportSymFn

{- | @SProp@-style uniqueness of identity proofs (proof irrelevance) obligation
for two '(:~=:)' witnesses of the exact same type, discharged by
"Dependent.Plugin.OTT" subject to the POPL 2006 totality gate.
-}
type ObsUip :: forall {a :: Type} {x :: a} {y :: a}. (x :~=: y) -> (x :~=: y) -> Constraint
class ObsUip p q where
    obsUipCo :: p :~: q

-- | Obtain a propositional equality between any two total proofs of @x :~=: y@.
obsUip ::
    forall {a :: Type} {x :: a} {y :: a} {p :: x :~=: y} {q :: x :~=: y}.
    (ObsUip p q) =>
    p :~: q
obsUip = obsUipCo @p @q
