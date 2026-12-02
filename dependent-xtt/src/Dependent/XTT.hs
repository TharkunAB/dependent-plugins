{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE StandaloneKindSignatures #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fwrite-source-equations -fwrite-totality #-}

{- | Reflection-free Exact Type Theory (XTT) path equality library for Dependent
Haskell.

This module implements an exact cubical path presentation following Sterling,
Angiuli, and Gratzer (/Cubical Syntax for Reflection-Free Extensional
Equality/, FSCD 2019 / JFP 2022), paired with the companion GHC plugin
"Dependent.Plugin.XTT".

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

=== Reflection-free design (not Nuprl/ETT)

Unlike Extensional Type Theory (Nuprl/ETT), @dependent-xtt@ never reflects
@x :~>: y@ into GHC's judgmental equality @~#@ or @(:~:)@:

* Having @notNotPath :: (not . not) :~>: id@ in scope does __not__ make
  @(not . not) ~# id@ or @Prop (not . not) ~# Prop id@ hold.
* Transport ('substPath', 'substPathSym') and coercion ('castPath',
  'coeEndpoints', 'coePath', 'coeConst', 'coePairL', 'coeMaybeL', 'coeListL',
  'coeFunL') are always explicit term-level eliminators.
* "Dependent.Plugin.XTT"'s @tcPlugin@ emits @Nominal@ @~#@ coercions __only__
  for boundary-sensitive exactness / UIP ('pathUip', 'pathPUip', and bare
  @[W] p ~# q@ strictly between paths sharing identical endpoints).

=== POPL 2006 moral contract

Haskell allows non-termination and @seq@ observation. In accordance with
Danielsson, Hughes, Jansson, and Gibbons (/Fast and Loose Reasoning is Morally
Correct/, POPL 2006), function paths 'FunPath' assert pointwise equality on
total, finite inputs and abstract over @seq@ on bottoms. Both the
@typeEvalPlugin@ and the @tcPlugin@ in "Dependent.Plugin.XTT" inspect GHC
totality metadata ('GHC.Types.Totality.VerdictTotal') before discharging any
rewrite, exactness coercion, or term-level eliminator.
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
    forcePath,

    -- * Type-level interval evaluation and line coercion (reduced by plugin)
    PathAt,
    PathPAt,
    CoeI,

    -- * Pure structural term-level line coercions
    coeConst,
    coePairL,
    coeMaybeL,
    coeListL,
    coeFunL,

    -- * Reflection-free explicit transport, line coercion, and exactness / UIP
    PathTransport (..),
    substPath,
    substPathSym,
    PathCast (..),
    castPath,
    coeEndpoints,
    XttCoe (..),
    coePath,
    PathUip (..),
    pathUip,
    PathPUip (..),
    pathPUip,
) where

import Data.Kind (Constraint, Type)
import Data.Type.Equality ((:~:) (Refl), type (~~))
import GHC.Matchability (U)
import Prelude (Either (..), Maybe (..), seq)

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

{- | Deeply force every structural constructor of a homogeneous path down to
'ReflPath' leaves (forcing 'FunPath' closures to WHNF).

Called automatically by "Dependent.Plugin.XTT"'s @PathTransport@ and
@PathCast@ eliminators before casting so nested divergent fake paths such as
@PairPath (error "boom1") (error "boom2")@ diverge safely instead of
segfaulting.
-}
forcePath :: forall {a :: Type} {x :: a} {y :: a}. (x :~>: y) -> ()
forcePath ReflPath = ()
forcePath (FunPath f) = f `seq` ()
forcePath (PairPath p1 p2) = forcePath p1 `seq` forcePath p2
forcePath (JustPath p) = forcePath p
forcePath (ConsPath p ps) = forcePath p `seq` forcePath ps
forcePath (LeftPath p) = forcePath p
forcePath (RightPath p) = forcePath p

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
-- Pure structural term-level line coercions
-- ---------------------------------------------------------------------------

-- | Pure identity coercion on a constant line @ConstL a@.
coeConst :: forall (a :: Type) (r :: I) (r' :: I). EvalLine (ConstL a) r -> EvalLine (ConstL a) r'
coeConst x = x

-- | Pure structural coercion on a product line @PairL l1 l2@.
coePairL ::
    forall (l1 :: Type) (l2 :: Type) (r :: I) (r' :: I).
    (EvalLine l1 r -> EvalLine l1 r') ->
    (EvalLine l2 r -> EvalLine l2 r') ->
    EvalLine (PairL l1 l2) r ->
    EvalLine (PairL l1 l2) r'
coePairL c1 c2 (x, y) = (c1 x, c2 y)

-- | Pure structural coercion on a 'MaybeL' line.
coeMaybeL ::
    forall (l :: Type) (r :: I) (r' :: I).
    (EvalLine l r -> EvalLine l r') ->
    EvalLine (MaybeL l) r ->
    EvalLine (MaybeL l) r'
coeMaybeL _ Nothing = Nothing
coeMaybeL c (Just x) = Just (c x)

-- | Pure structural coercion on a 'ListL' line.
coeListL ::
    forall (l :: Type) (r :: I) (r' :: I).
    (EvalLine l r -> EvalLine l r') ->
    EvalLine (ListL l) r ->
    EvalLine (ListL l) r'
coeListL c = go
  where
    go [] = []
    go (x : xs) = c x : go xs

-- | Pure structural coercion on a function line @FunL l1 l2@ (contravariant in domain).
coeFunL ::
    forall (l1 :: Type) (l2 :: Type) (r :: I) (r' :: I).
    (EvalLine l1 r' -> EvalLine l1 r) ->
    (EvalLine l2 r -> EvalLine l2 r') ->
    EvalLine (FunL l1 l2) r ->
    EvalLine (FunL l1 l2) r'
coeFunL c1 c2 f x = c2 (f (c1 x))

-- ---------------------------------------------------------------------------
-- Reflection-free explicit transport, line coercion, and exactness / UIP
-- ---------------------------------------------------------------------------

{- | Reflection-free term-level XTT transport constraint discharged by
"Dependent.Plugin.XTT" as explicit functions @(x :~>: y) -> p x -> p y@ and
@(x :~>: y) -> p y -> p x@ subject to the POPL 2006 totality gate.

Never exposes @p x :~: p y@ or @x ~# y@.
-}
type PathTransport :: forall {a :: Type}. (a -> Type) -> a -> a -> Constraint
class PathTransport p x y where
    pathTransportFn :: (x :~>: y) -> p x -> p y
    pathTransportSymFn :: (x :~>: y) -> p y -> p x

-- | Explicitly transport @p x@ to @p y@ along @x :~>: y@ (reflection-free).
substPath ::
    forall {a :: Type} {p :: a -> Type} {x :: a} {y :: a}.
    (PathTransport p x y) =>
    (x :~>: y) ->
    p x ->
    p y
substPath = pathTransportFn

-- | Explicitly transport @p y@ to @p x@ symmetrically along @x :~>: y@.
substPathSym ::
    forall {a :: Type} {p :: a -> Type} {x :: a} {y :: a}.
    (PathTransport p x y) =>
    (x :~>: y) ->
    p y ->
    p x
substPathSym = pathTransportSymFn

{- | Reflection-free term-level cast along an explicit type path @a :~>: b@,
implemented via a strict @Representational@ cast (never exposing @a :~: b@).
-}
type PathCast :: Type -> Type -> Constraint
class PathCast a b where
    pathCastFn :: (a :~>: b) -> a -> b

-- | Coerce a value from @a@ to @b@ along an explicit type path @a :~>: b@.
castPath :: forall {a :: Type} {b :: Type}. (PathCast a b) => (a :~>: b) -> a -> b
castPath = pathCastFn

-- | Coerce along an 'EndpointsL' line given an explicit type path @a :~>: b@.
coeEndpoints ::
    forall {a :: Type} {b :: Type}.
    (PathCast a b) =>
    (a :~>: b) ->
    EvalLine (EndpointsL a b) 'I0 ->
    EvalLine (EndpointsL a b) 'I1
coeEndpoints = pathCastFn

{- | Reflection-free term-level XTT line coercion obligation discharged by
"Dependent.Plugin.XTT" as an explicit function @EvalLine l r -> EvalLine l r'@
ONLY when @r ~ r'@ (regularity) or @l@ is constant across endpoints.

Never emits @EvalLine l r :~: EvalLine l r'@ or @~#@.
-}
type XttCoe :: Type -> I -> I -> Constraint
class XttCoe l r r' where
    xttCoeFn :: EvalLine l r -> EvalLine l r'

-- | Coerce a value along a type line @l@ from interval point @r@ to @r'@.
coePath ::
    forall (l :: Type) (r :: I) (r' :: I).
    (XttCoe l r r') =>
    EvalLine l r ->
    EvalLine l r'
coePath = xttCoeFn @l @r @r'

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
