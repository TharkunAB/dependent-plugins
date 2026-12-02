{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -fwrite-source-equations -fwrite-totality #-}

{- | Exact Type Theory (XTT) path equality library for Dependent Haskell.

This module implements an exact cubical path presentation following Sterling,
Angiuli, and Gratzer (2022), paired with the companion GHC plugin
"Dependent.Plugin.XTT" (which installs both a @typeEvalPlugin@ and a
@tcPlugin@).

=== Architecture

* __Exact cubical interval__: 'I' with endpoints 'I0' and 'I1'.
* __Type lines__: first-class line constructors ('ConstL', 'PairL', 'MaybeL',
  'ListL', 'FunL', 'EndpointsL') interpreted by the open type family 'EvalLine'.
* __Paths and dependent paths__: 'Path' supports definitional function
  extensionality ('funExtPath', 'happlyPath') and constructive symmetry and
  transitivity ('symPath', 'transPath'). 'PathP' lifts paths over arbitrary
  lines @l@.
* __Type-level interval evaluation and coercion__: 'PathAt', 'PathPAt', and
  'CoeI' are reduced by "Dependent.Plugin.XTT"'s @typeEvalPlugin@.
* __Boundary-sensitive exactness and transport__: 'pathUip', 'pathPUip',
  'substPath', 'castPath', and 'coePath' are discharged by
  "Dependent.Plugin.XTT"'s @tcPlugin@.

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
    -- * Exact cubical interval and primitives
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
    Path (..),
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
    castPath,
    XttCoe (..),
    coePath,
    PathUip (..),
    pathUip,
    PathPUip (..),
    pathPUip,
) where

import Data.Kind (Type)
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

{- | Homogeneous XTT path between @x :: a@ and @y :: a@.

Every constructor preserves endpoint soundness: @Path Bool 'True 'False@ is
uninhabited, while function paths 'FunPath' give definitional function
extensionality without axioms.
-}
type Path :: forall (a :: Type) -> a -> a -> Type
data Path a x y where
    -- | Constant (reflexivity) path between @x@ and @x@.
    ReflPath ::
        forall (a :: Type) (x :: a).
        Path a x x
    -- | Pointwise function path (definitional function extensionality).
    FunPath ::
        forall (a :: Type) (b :: Type) (f :: a %U -> b) (g :: a %U -> b).
        (foreach (x :: a) -> Path b (f x) (g x)) ->
        Path (a %U -> b) f g
    -- | Component-wise path between pairs.
    PairPath ::
        forall (a :: Type) (b :: Type) (x1 :: a) (y1 :: b) (x2 :: a) (y2 :: b).
        Path a x1 x2 ->
        Path b y1 y2 ->
        Path (a, b) '(x1, y1) '(x2, y2)
    -- | Congruence path under 'Just'.
    JustPath ::
        forall (a :: Type) (x :: a) (y :: a).
        Path a x y ->
        Path (Maybe a) ('Just x) ('Just y)
    -- | Congruence path under list cons.
    ConsPath ::
        forall (a :: Type) (x :: a) (y :: a) (xs :: [a]) (ys :: [a]).
        Path a x y ->
        Path [a] xs ys ->
        Path [a] (x ': xs) (y ': ys)
    -- | Congruence path under 'Left'.
    LeftPath ::
        forall (a :: Type) (b :: Type) (x :: a) (y :: a).
        Path a x y ->
        Path (Either a b) ('Left x) ('Left y)
    -- | Congruence path under 'Right'.
    RightPath ::
        forall (a :: Type) (b :: Type) (x :: b) (y :: b).
        Path b x y ->
        Path (Either a b) ('Right x) ('Right y)

-- | Dependent XTT path over a type line @l@, connecting @x :: EvalLine l 'I0@
-- to @y :: EvalLine l 'I1@.
type PathP :: forall (l :: Type) -> EvalLine l 'I0 -> EvalLine l 'I1 -> Type
data PathP l x y where
    -- | Constant dependent path over a constant line @ConstL a@.
    ReflPathP ::
        forall (a :: Type) (x :: a).
        PathP (ConstL a) x x
    -- | Lift a homogeneous 'Path' into a dependent path over @ConstL a@.
    FromPath ::
        forall (a :: Type) (x :: a) (y :: a).
        Path a x y ->
        PathP (ConstL a) x y
    -- | Product dependent path over @PairL l1 l2@.
    PairPathP ::
        forall
            (l1 :: Type)
            (l2 :: Type)
            (x1 :: EvalLine l1 'I0)
            (y1 :: EvalLine l2 'I0)
            (x2 :: EvalLine l1 'I1)
            (y2 :: EvalLine l2 'I1).
        PathP l1 x1 x2 ->
        PathP l2 y1 y2 ->
        PathP (PairL l1 l2) '(x1, y1) '(x2, y2)
    -- | Dependent path over any line whose endpoints agree propositionally.
    DiagPathP ::
        forall (l :: Type) (x :: EvalLine l 'I0) (y :: EvalLine l 'I1).
        (x ~~ y) =>
        PathP l x y

-- | Constant (reflexivity) path at any term @x :: a@.
reflPath :: forall (a :: Type) (x :: a). Path a x x
reflPath = ReflPath

-- | Convert a GHC propositional equality into an XTT 'Path'.
fromEqPath :: forall (a :: Type) (x :: a) (y :: a). x :~: y -> Path a x y
fromEqPath Refl = ReflPath

-- | Constructive path inversion (symmetry) for any type @a@.
symPath :: forall (a :: Type) (x :: a) (y :: a). Path a x y -> Path a y x
symPath ReflPath = ReflPath
symPath (FunPath h) = FunPath (\z -> symPath (h z))
symPath (PairPath p1 p2) = PairPath (symPath p1) (symPath p2)
symPath (JustPath p) = JustPath (symPath p)
symPath (ConsPath p ps) = ConsPath (symPath p) (symPath ps)
symPath (LeftPath p) = LeftPath (symPath p)
symPath (RightPath p) = RightPath (symPath p)

-- | Constructive path composition (transitivity) for any type @a@.
transPath ::
    forall (a :: Type) (x :: a) (y :: a) (z :: a).
    Path a x y ->
    Path a y z ->
    Path a x z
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
    forall (a :: Type) (b :: Type) (f :: a %U -> b) (g :: a %U -> b).
    (foreach (x :: a) -> Path b (f x) (g x)) ->
    Path (a %U -> b) f g
funExtPath = FunPath

-- | Pointwise elimination of a function 'Path'.
happlyPath ::
    forall (a :: Type) (b :: Type) (f :: a %U -> b) (g :: a %U -> b).
    Path (a %U -> b) f g ->
    foreach (x :: a) ->
    Path b (f x) (g x)
happlyPath ReflPath _ = ReflPath
happlyPath (FunPath h) x = h x

-- ---------------------------------------------------------------------------
-- Type-level interval evaluation and coercion (reduced by Dependent.Plugin.XTT)
-- ---------------------------------------------------------------------------

{- | Evaluate a homogeneous path @p :: 'Path' a x y@ at an interval point
@i :: 'I'@.

"Dependent.Plugin.XTT" reduces 'PathAt' through GHC's @typeEvalPlugin@ hook:

* @PathAt a x y p 'I0 ==> x@
* @PathAt a x y p 'I1 ==> y@
* @PathAt a x x 'ReflPath i ==> x@
* @PathAt (a, b) '(x1, y1) '(x2, y2) ('PairPath p1 p2) i ==> '(PathAt a x1 x2 p1 i, PathAt b y1 y2 p2 i)@
-}
type family PathAt (a :: Type) (x :: a) (y :: a) (p :: Path a x y) (i :: I) :: a

{- | Evaluate a dependent path @p :: 'PathP' l x y@ at an interval point
@i :: 'I'@.

"Dependent.Plugin.XTT" reduces 'PathPAt' through GHC's @typeEvalPlugin@ hook:

* @PathPAt l x y p 'I0 ==> x@
* @PathPAt l x y p 'I1 ==> y@
* @PathPAt (ConstL a) x x 'ReflPathP i ==> x@
* @PathPAt (ConstL a) x y ('FromPath p) i ==> PathAt a x y p i@
* @PathPAt (PairL l1 l2) '(x1, y1) '(x2, y2) ('PairPathP p1 p2) i ==> '(PathPAt l1 x1 x2 p1 i, PathPAt l2 y1 y2 p2 i)@
-}
type family PathPAt
    (l :: Type)
    (x :: EvalLine l 'I0)
    (y :: EvalLine l 'I1)
    (p :: PathP l x y)
    (i :: I) ::
    EvalLine l i

{- | Type-level XTT coercion along a line @l@ from interval endpoint @r@ to
@r'@.

"Dependent.Plugin.XTT" reduces 'CoeI' through GHC's @typeEvalPlugin@ hook:

* Regularity: @CoeI l r r x ==> x@ for any open line @l@ and open endpoint @r@.
* Constant line: @CoeI (ConstL a) r r' x ==> x@.
* Structural lines: component-wise reduction on 'PairL', 'MaybeL', and 'ListL'.
-}
type family CoeI (l :: Type) (r :: I) (r' :: I) (x :: EvalLine l r) :: EvalLine l r'

-- ---------------------------------------------------------------------------
-- Plugin-discharged transport, line coercion, and boundary-sensitive exactness
-- ---------------------------------------------------------------------------

{- | Constraint wrapper carrying a constructed 'Path' witness into the GHC
constraint solver context. Introduce this constraint with 'withPath'.
-}
class PathGiven (a :: Type) (x :: a) (y :: a) where
    pathWitness :: Path a x y

{- | Bring a constructed 'Path' into scope as a Given 'PathGiven' constraint so
"Dependent.Plugin.XTT" can discharge 'substPath', 'castPath', and bare
@[W] p x ~# p y@ transport obligations within the continuation.
-}
withPath ::
    forall (a :: Type) (x :: a) (y :: a) (r :: Type).
    Path a x y ->
    ((PathGiven a x y) => r) ->
    r
withPath = withDict @(PathGiven a x y)

{- | Transport obligation discharged by "Dependent.Plugin.XTT" when a Given
'PathGiven' witness for @x@ and @y@ is in scope and passes the POPL 2006
totality gate.
-}
class PathTransport (a :: Type) (p :: a -> Type) (x :: a) (y :: a) where
    pathTransportCo :: p x :~: p y

{- | Transport a value of type @p x@ to @p y@ using a Given 'PathGiven' witness
checked by "Dependent.Plugin.XTT".
-}
substPath ::
    forall (a :: Type) (p :: a -> Type) (x :: a) (y :: a).
    (PathGiven a x y, PathTransport a p x y) =>
    p x ->
    p y
substPath px = case pathTransportCo @a @p @x @y of Refl -> px

{- | Transport a value along a bare nominal equality @p x ~ p y@ discharged by
"Dependent.Plugin.XTT" from an in-scope 'PathGiven' witness.
-}
castPath ::
    forall (a :: Type) (p :: a -> Type) (x :: a) (y :: a).
    (p x ~ p y) =>
    p x ->
    p y
castPath px = px

{- | Term-level XTT line coercion obligation discharged by
"Dependent.Plugin.XTT" when @r ~ r'@ (regularity), @l@ is constant across
endpoints, or a totality-verified Given @PathGiven Type (EvalLine l r) (EvalLine l r')@
is in scope.
-}
class XttCoe (l :: Type) (r :: I) (r' :: I) where
    xttCoeProof :: EvalLine l r :~: EvalLine l r'

-- | Coerce a value along a type line @l@ from interval point @r@ to @r'@.
coePath ::
    forall (l :: Type) (r :: I) (r' :: I).
    (XttCoe l r r') =>
    EvalLine l r ->
    EvalLine l r'
coePath x = case xttCoeProof @l @r @r' of Refl -> x

{- | Boundary-sensitive exactness (UIP) obligation for two homogeneous 'Path'
witnesses sharing the exact same carrier @a@ and endpoints @x@ and @y@.
-}
class PathUip (a :: Type) (x :: a) (y :: a) (p :: Path a x y) (q :: Path a x y) where
    pathUipCo :: p :~: q

-- | Obtain a propositional equality between any two total paths sharing endpoints.
pathUip ::
    forall (a :: Type) (x :: a) (y :: a) (p :: Path a x y) (q :: Path a x y).
    (PathUip a x y p q) =>
    p :~: q
pathUip = pathUipCo @a @x @y @p @q

{- | Boundary-sensitive exactness (UIP) obligation for two dependent 'PathP'
witnesses sharing the exact same line @l@ and endpoints @x@ and @y@.
-}
class
    PathPUip
        (l :: Type)
        (x :: EvalLine l 'I0)
        (y :: EvalLine l 'I1)
        (p :: PathP l x y)
        (q :: PathP l x y)
    where
    pathPUipCo :: p :~: q

-- | Obtain a propositional equality between any two total dependent paths
-- sharing line and endpoints.
pathPUip ::
    forall
        (l :: Type)
        (x :: EvalLine l 'I0)
        (y :: EvalLine l 'I1)
        (p :: PathP l x y)
        (q :: PathP l x y).
    (PathPUip l x y p q) =>
    p :~: q
pathPUip = pathPUipCo @l @x @y @p @q
