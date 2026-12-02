{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE QuantifiedConstraints #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fwrite-source-equations -fwrite-totality #-}

{- | Exact Type Theory (XTT) path equality library for Dependent Haskell.

This module implements an exact cubical path presentation following Sterling,
Angiuli, and Gratzer (2022), paired with the companion GHC plugin
"Dependent.Plugin.XTT" (which installs both a @typeEvalPlugin@ and a
@tcPlugin@).

The primary homogeneous path type is the poly-kinded infix operator
'(:~>:)' (also aliased as 'Path'), which infers the carrier type @a@
automatically:

@
notNotPath :: (not . not) :~>: id
notNotPath = funExtPath go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~>: id b
    go True  = ReflPath
    go False = ReflPath

transportProp :: Prop (not . not) -> Prop id
transportProp = substPath notNotPath
@

=== Architecture

* __Exact cubical interval__: 'I' with endpoints 'I0' and 'I1'.
* __Type lines__: first-class line constructors ('ConstL', 'PairL', 'MaybeL',
  'ListL', 'FunL', 'EndpointsL') interpreted by the open type family 'EvalLine'.
* __Paths and dependent paths__: '(:~>:)' (aliased as 'Path') supports
  definitional function extensionality ('funExtPath', 'happlyPath') and
  constructive symmetry and transitivity ('symPath', 'transPath'). 'PathP'
  lifts paths over arbitrary lines @l@.
* __Type-level interval evaluation and coercion__: 'PathAt', 'PathPAt', and
  'CoeI' are reduced by "Dependent.Plugin.XTT"'s @typeEvalPlugin@. Both
  'PathAt' and 'PathPAt' infer the carrier and endpoints from the path argument
  (@PathAt p 'I0@).
* __Boundary-sensitive exactness and transport__: 'pathUip', 'pathPUip',
  'substPath', 'substPathSym', 'castPath', and 'coePath' are discharged by
  "Dependent.Plugin.XTT"'s @tcPlugin@ with zero manual type applications.

=== POPL 2006 moral contract

Haskell allows non-termination and @seq@ observation. In accordance with
Danielsson, Hughes, Jansson, and Gibbons (/Fast and Loose Reasoning is Morally
Correct/, POPL 2006), function paths 'FunPath' assert pointwise equality on
total, finite inputs and abstract over @seq@ on bottoms. Both the
@typeEvalPlugin@ and the @tcPlugin@ in "Dependent.Plugin.XTT" inspect GHC
totality metadata ('GHC.Types.Totality.VerdictTotal') before discharging any
rewrite, transport, coercion, or exactness obligation.
-}
module Dependent.XTT (
    -- * Exact cubical interval and certified total combinators
    I (..),
    Nat (..),
    id (..),
    (.) (..),
    not (..),
    map (..),
    shunt (..),
    reverse (..),

    -- * Type lines
    EvalLine,
    ConstL,
    PairL,
    MaybeL,
    ListL,
    FunL,
    EndpointsL,

    -- * Homogeneous and dependent paths
    type (:~>:) (..),
    Path,
    PathOf,
    PathP (..),
    reflPath,
    fromEqPath,
    symPath,
    transPath,
    funExtPath,
    happlyPath,

    -- * Type-level interval evaluation and line coercion (reduced by plugin)
    PathAt,
    PathPAt,
    CoeI,

    -- * Plugin-discharged transport, line coercion, and boundary-sensitive UIP
    PathGiven (..),
    withPath,
    PathTransport (..),
    substPath,
    substPathSym,
    castPath,
    XttCoe (..),
    coePath,
    PathUip (..),
    pathUip,
    PathPUip (..),
    pathPUip,
) where

import Data.Kind (Constraint, Type)
import Data.Type.Equality ((:~:) (Refl), type (~), type (~~))
import GHC.Exts (withDict)
import GHC.Matchability (U)
import Prelude (Either (..), Maybe (..))

import Dependent.XTT.Primitives (
    I (..),
    Nat (..),
    id (..),
    map (..),
    not (..),
    reverse (..),
    shunt (..),
    (.) (..),
 )

-- ---------------------------------------------------------------------------
-- Type lines (I -> Type)
-- ---------------------------------------------------------------------------

-- | Constant line of types evaluating to @a@ at every interval point.
data ConstL (a :: Type)

-- | Product line of types pairing two lines @l1@ and @l2@.
data PairL (l1 :: Type) (l2 :: Type)

-- | 'Maybe' line lifting a line @l@.
data MaybeL (l :: Type)

-- | List line lifting a line @l@.
data ListL (l :: Type)

-- | Function line from @l1@ to @l2@.
data FunL (l1 :: Type) (l2 :: Type)

-- | Endpoint-indexed line evaluating to @a@ at 'I0' and @b@ at 'I1'.
data EndpointsL (a :: Type) (b :: Type)

-- | Evaluate a syntactic type line @l@ at an interval point @i :: 'I'@.
type EvalLine :: Type -> I -> Type
type family EvalLine l i

type instance EvalLine (ConstL a) _ = a
type instance EvalLine (PairL l1 l2) i = (EvalLine l1 i, EvalLine l2 i)
type instance EvalLine (MaybeL l) i = Maybe (EvalLine l i)
type instance EvalLine (ListL l) i = [EvalLine l i]
type instance EvalLine (FunL l1 l2) i = EvalLine l1 i %U -> EvalLine l2 i
type instance EvalLine (EndpointsL a _) 'I0 = a
type instance EvalLine (EndpointsL _ b) 'I1 = b

-- ---------------------------------------------------------------------------
-- Homogeneous and dependent paths
-- ---------------------------------------------------------------------------

infix 4 :~>:

{- | Poly-kinded infix homogeneous XTT path operator between @x :: a@ and
@y :: a@, with the carrier type @a@ inferred automatically.

Every constructor preserves endpoint soundness: @'True :~>: 'False@ is
uninhabited, while function paths 'FunPath' give definitional function
extensionality without axioms.
-}
type (:~>:) :: forall {a :: Type}. a -> a -> Type
data (x :: a) :~>: (y :: a) where
    -- | Constant (reflexivity) path between @x@ and @x@.
    ReflPath ::
        forall {a :: Type} {x :: a}.
        x :~>: x
    -- | Pointwise function path (definitional function extensionality).
    FunPath ::
        forall {a :: Type} {b :: Type} {f :: a %U -> b} {g :: a %U -> b}.
        (foreach (x :: a) -> f x :~>: g x) ->
        f :~>: g
    -- | Component-wise path between pairs.
    PairPath ::
        forall {a :: Type} {b :: Type} {x1 :: a} {y1 :: b} {x2 :: a} {y2 :: b}.
        (x1 :~>: x2) ->
        (y1 :~>: y2) ->
        '(x1, y1) :~>: '(x2, y2)
    -- | Congruence path under 'Just'.
    JustPath ::
        forall {a :: Type} {x :: a} {y :: a}.
        (x :~>: y) ->
        'Just x :~>: 'Just y
    -- | Congruence path under list cons.
    ConsPath ::
        forall {a :: Type} {x :: a} {y :: a} {xs :: [a]} {ys :: [a]}.
        (x :~>: y) ->
        (xs :~>: ys) ->
        (x ': xs) :~>: (y ': ys)
    -- | Congruence path under 'Left'.
    LeftPath ::
        forall {a :: Type} {b :: Type} {x :: a} {y :: a}.
        (x :~>: y) ->
        ('Left x :: Either a b) :~>: ('Left y :: Either a b)
    -- | Congruence path under 'Right'.
    RightPath ::
        forall {a :: Type} {b :: Type} {x :: b} {y :: b}.
        (x :~>: y) ->
        ('Right x :: Either a b) :~>: ('Right y :: Either a b)

-- | Prefix/backtick alias for '(:~>:)' with inferred carrier type @a@.
type Path :: forall {a :: Type}. a -> a -> Type
type Path = (:~>:)

-- | Explicit-carrier alias for '(:~>:)' when supplying @a@ visibly is desired.
type PathOf :: forall (a :: Type) -> a -> a -> Type
type PathOf a x y = (x :: a) :~>: (y :: a)

-- | Dependent XTT path over a type line @l@, connecting @x :: EvalLine l 'I0@
-- to @y :: EvalLine l 'I1@.
type PathP :: forall (l :: Type) -> EvalLine l 'I0 -> EvalLine l 'I1 -> Type
data PathP l x y where
    -- | Constant dependent path over a constant line @ConstL a@.
    ReflPathP ::
        forall {a :: Type} {x :: a}.
        PathP (ConstL a) x x
    -- | Lift a homogeneous '(:~>:)' path into a dependent path over @ConstL a@.
    FromPath ::
        forall {a :: Type} {x :: a} {y :: a}.
        (x :~>: y) ->
        PathP (ConstL a) x y
    -- | Product dependent path over @PairL l1 l2@.
    PairPathP ::
        forall
            {l1 :: Type}
            {l2 :: Type}
            {x1 :: EvalLine l1 'I0}
            {y1 :: EvalLine l2 'I0}
            {x2 :: EvalLine l1 'I1}
            {y2 :: EvalLine l2 'I1}.
        PathP l1 x1 x2 ->
        PathP l2 y1 y2 ->
        PathP (PairL l1 l2) '(x1, y1) '(x2, y2)
    -- | Dependent path over any line whose endpoints agree propositionally.
    DiagPathP ::
        forall {l :: Type} {x :: EvalLine l 'I0} {y :: EvalLine l 'I1}.
        (x ~~ y) =>
        PathP l x y

-- | Constant (reflexivity) path at any term @x :: a@.
reflPath :: forall {a :: Type} {x :: a}. x :~>: x
reflPath = ReflPath

-- | Convert a GHC propositional equality into an XTT path.
fromEqPath :: forall {a :: Type} {x :: a} {y :: a}. (x :~: y) -> (x :~>: y)
fromEqPath Refl = ReflPath

-- | Constructive path inversion (symmetry) for any type @a@.
symPath :: forall {a :: Type} {x :: a} {y :: a}. (x :~>: y) -> (y :~>: x)
symPath ReflPath = ReflPath
symPath (FunPath h) = FunPath (\z -> symPath (h z))
symPath (PairPath p1 p2) = PairPath (symPath p1) (symPath p2)
symPath (JustPath p) = JustPath (symPath p)
symPath (ConsPath p ps) = ConsPath (symPath p) (symPath ps)
symPath (LeftPath p) = LeftPath (symPath p)
symPath (RightPath p) = RightPath (symPath p)

-- | Constructive path composition (transitivity) for any type @a@.
transPath ::
    forall {a :: Type} {x :: a} {y :: a} {z :: a}.
    (x :~>: y) ->
    (y :~>: z) ->
    (x :~>: z)
transPath ReflPath q = q
transPath p ReflPath = p
transPath (FunPath h1) q = FunPath (\w -> transPath (h1 w) (happlyPath q w))
transPath (PairPath p1 p2) (PairPath q1 q2) = PairPath (transPath p1 q1) (transPath p2 q2)
transPath (JustPath p) (JustPath q) = JustPath (transPath p q)
transPath (ConsPath p ps) (ConsPath q qs) = ConsPath (transPath p q) (transPath ps qs)
transPath (LeftPath p) (LeftPath q) = LeftPath (transPath p q)
transPath (RightPath p) (RightPath q) = RightPath (transPath p q)

-- | Definitional function extensionality in XTT.
funExtPath ::
    forall {a :: Type} {b :: Type} {f :: a %U -> b} {g :: a %U -> b}.
    (foreach (x :: a) -> f x :~>: g x) ->
    f :~>: g
funExtPath = FunPath

-- | Pointwise elimination of a function path.
happlyPath ::
    forall {a :: Type} {b :: Type} {f :: a %U -> b} {g :: a %U -> b}.
    (f :~>: g) ->
    foreach (x :: a) ->
    f x :~>: g x
happlyPath ReflPath _ = ReflPath
happlyPath (FunPath h) x = h x

-- ---------------------------------------------------------------------------
-- Type-level interval evaluation and coercion (reduced by Dependent.Plugin.XTT)
-- ---------------------------------------------------------------------------

{- | Evaluate a homogeneous path @p :: x :~>: y@ at an interval point
@i :: 'I'@, with the carrier @a@ and endpoints @x@, @y@ inferred from @p@.

"Dependent.Plugin.XTT" reduces 'PathAt' through GHC's @typeEvalPlugin@ hook:

* @PathAt p 'I0 ==> x@
* @PathAt p 'I1 ==> y@
* @PathAt 'ReflPath i ==> x@
* @PathAt ('PairPath p1 p2) i ==> '(PathAt p1 i, PathAt p2 i)@
-}
type PathAt :: forall {a :: Type} {x :: a} {y :: a}. (x :~>: y) -> I -> a
type family PathAt p i

{- | Evaluate a dependent path @p :: 'PathP' l x y@ at an interval point
@i :: 'I'@, with @l@, @x@, and @y@ inferred from @p@.

"Dependent.Plugin.XTT" reduces 'PathPAt' through GHC's @typeEvalPlugin@ hook:

* @PathPAt p 'I0 ==> x@
* @PathPAt p 'I1 ==> y@
* @PathPAt 'ReflPathP i ==> x@
* @PathPAt ('FromPath p) i ==> PathAt p i@
* @PathPAt ('PairPathP p1 p2) i ==> '(PathPAt p1 i, PathPAt p2 i)@
-}
type PathPAt ::
    forall {l :: Type} {x :: EvalLine l 'I0} {y :: EvalLine l 'I1}.
    PathP l x y ->
    forall (i :: I) ->
    EvalLine l i
type family PathPAt p i

{- | Type-level XTT coercion along a line @l@ from interval endpoint @r@ to
@r'@.

"Dependent.Plugin.XTT" reduces 'CoeI' through GHC's @typeEvalPlugin@ hook:

* Regularity: @CoeI l r r x ==> x@ for any open line @l@ and open endpoint @r@.
* Constant line: @CoeI (ConstL a) r r' x ==> x@.
* Structural lines: component-wise reduction on 'PairL', 'MaybeL', and 'ListL'.
-}
type CoeI :: forall (l :: Type) (r :: I) (r' :: I) -> EvalLine l r -> EvalLine l r'
type family CoeI l r r' x

-- ---------------------------------------------------------------------------
-- Plugin-discharged transport, line coercion, and boundary-sensitive exactness
-- ---------------------------------------------------------------------------

{- | Constraint wrapper carrying a constructed '(:~>:)' path into the GHC
constraint solver context. Introduce this constraint with 'withPath'.
-}
type PathGiven :: forall {a :: Type}. a -> a -> Constraint
class PathGiven x y where
    pathWitness :: x :~>: y

{- | Bring a constructed '(:~>:)' path into scope as a Given 'PathGiven'
constraint so "Dependent.Plugin.XTT" can discharge bare @[W] p x ~# p y@
transport obligations and 'castPath' within the continuation.
-}
withPath ::
    forall {a :: Type} {x :: a} {y :: a} {r :: Type}.
    (x :~>: y) ->
    ((PathGiven x y) => r) ->
    r
withPath = withDict @(PathGiven x y)

{- | Transport obligation discharged by "Dependent.Plugin.XTT" when a Given
'PathGiven' witness for @x@ and @y@ is in scope and passes the POPL 2006
totality gate.
-}
type PathTransport :: forall {a :: Type}. (a -> Type) -> a -> a -> Constraint
class PathTransport p x y where
    pathTransportCo :: p x :~: p y

{- | Transport a value of type @p x@ to @p y@ directly along a path @x :~>: y@,
with no manual type applications or 'withPath' wrapper.
-}
substPath ::
    forall {a :: Type} {p :: a -> Type} {x :: a} {y :: a}.
    ((PathGiven x y) => PathTransport p x y) =>
    (x :~>: y) ->
    p x ->
    p y
substPath eq px = withPath eq (case pathTransportCo @p @x @y of Refl -> px)

-- | Symmetric transport from @p y@ to @p x@ directly along @x :~>: y@.
substPathSym ::
    forall {a :: Type} {p :: a -> Type} {x :: a} {y :: a}.
    ((PathGiven x y) => PathTransport p y x) =>
    (x :~>: y) ->
    p y ->
    p x
substPathSym eq py = withPath eq (case pathTransportCo @p @y @x of Refl -> py)

{- | Transport a value along a bare nominal equality @p x ~ p y@ discharged by
"Dependent.Plugin.XTT" from an in-scope 'PathGiven' witness.
-}
castPath ::
    forall {a :: Type} {p :: a -> Type} {x :: a} {y :: a}.
    (p x ~ p y) =>
    p x ->
    p y
castPath px = px

{- | Term-level XTT line coercion obligation discharged by
"Dependent.Plugin.XTT" when @r ~ r'@ (regularity), @l@ is constant across
endpoints, or a totality-verified Given @PathGiven (EvalLine l r) (EvalLine l r')@
is in scope.
-}
type XttCoe :: Type -> I -> I -> Constraint
class XttCoe l r r' where
    xttCoeProof :: EvalLine l r :~: EvalLine l r'

-- | Coerce a value along a type line @l@ from interval point @r@ to @r'@.
coePath ::
    forall (l :: Type) (r :: I) (r' :: I).
    (XttCoe l r r') =>
    EvalLine l r ->
    EvalLine l r'
coePath x = case xttCoeProof @l @r @r' of Refl -> x

{- | Boundary-sensitive exactness (UIP) obligation for two homogeneous '(:~>:)'
paths sharing the exact same carrier @a@ and endpoints @x@ and @y@.
-}
type PathUip :: forall {a :: Type} {x :: a} {y :: a}. (x :~>: y) -> (x :~>: y) -> Constraint
class PathUip p q where
    pathUipCo :: p :~: q

-- | Obtain a propositional equality between any two total paths sharing endpoints.
pathUip ::
    forall {a :: Type} {x :: a} {y :: a} {p :: x :~>: y} {q :: x :~>: y}.
    (PathUip p q) =>
    p :~: q
pathUip = pathUipCo @p @q

{- | Boundary-sensitive exactness (UIP) obligation for two dependent 'PathP'
witnesses sharing the exact same line @l@ and endpoints @x@ and @y@.
-}
type PathPUip ::
    forall {l :: Type} {x :: EvalLine l 'I0} {y :: EvalLine l 'I1}.
    PathP l x y ->
    PathP l x y ->
    Constraint
class PathPUip p q where
    pathPUipCo :: p :~: q

{- | Obtain a propositional equality between any two total dependent paths
sharing line and endpoints.
-}
pathPUip ::
    forall
        {l :: Type}
        {x :: EvalLine l 'I0}
        {y :: EvalLine l 'I1}
        {p :: PathP l x y}
        {q :: PathP l x y}.
    (PathPUip p q) =>
    p :~: q
pathPUip = pathPUipCo @p @q
