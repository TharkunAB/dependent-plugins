{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE PolyKinds #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.XTT -fplugin-opt=Dependent.Plugin.XTT:strict-total #-}

{- | Separate-module client verifying that "Dependent.Plugin.XTT"'s
@typeEvalPlugin@ and @tcPlugin@ work across module boundaries on 'PathAt',
'PathPAt', 'CoeI', and 'coePath'.
-}
module Client (
    clientPathAtI0,
    clientPathAtI1,
    clientPathAtRefl,
    clientPathAtPair,
    clientPathPAtI0,
    clientPathPAtI1,
    clientPathPAtRefl,
    clientPathPAtFromPath,
    clientPathPAtPair,
    clientCoeIRegularity,
    clientCoeIConst,
    clientCoeIPair,
    clientCoeIMaybeJust,
    clientCoeIListCons,
    clientCoePathConst,
    clientCoePathReg,
) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Prelude (Bool, Maybe (..))

import Dependent.XTT (
    CoeI,
    ConstL,
    EvalLine,
    I (..),
    ListL,
    MaybeL,
    PairL,
    Path (..),
    PathAt,
    PathP (..),
    PathPAt,
    coePath,
 )

-- | Boundary rule: @PathAt a x y p 'I0 ==> x@ for any open @a@, @x@, @y@, @p@.
clientPathAtI0 ::
    forall (a :: Type) (x :: a) (y :: a) (p :: Path a x y).
    PathAt a x y p 'I0 :~: x
clientPathAtI0 = Refl

-- | Boundary rule: @PathAt a x y p 'I1 ==> y@ for any open @a@, @x@, @y@, @p@.
clientPathAtI1 ::
    forall (a :: Type) (x :: a) (y :: a) (p :: Path a x y).
    PathAt a x y p 'I1 :~: y
clientPathAtI1 = Refl

-- | Constant path rule: @PathAt a x x 'ReflPath i ==> x@ for open @i :: I@.
clientPathAtRefl ::
    forall (a :: Type) (x :: a) (i :: I).
    PathAt a x x 'ReflPath i :~: x
clientPathAtRefl = Refl

-- | Product path rule: @PathAt@ distributes over @'PairPath@ at open @i :: I@.
clientPathAtPair ::
    forall
        (a :: Type)
        (b :: Type)
        (x1 :: a)
        (y1 :: b)
        (x2 :: a)
        (y2 :: b)
        (p1 :: Path a x1 x2)
        (p2 :: Path b y1 y2)
        (i :: I).
    PathAt (a, b) '(x1, y1) '(x2, y2) ('PairPath p1 p2) i
        :~: '(PathAt a x1 x2 p1 i, PathAt b y1 y2 p2 i)
clientPathAtPair = Refl

-- | Dependent boundary rule at @'I0@.
clientPathPAtI0 ::
    forall (l :: Type) (x :: EvalLine l 'I0) (y :: EvalLine l 'I1) (p :: PathP l x y).
    PathPAt l x y p 'I0 :~: x
clientPathPAtI0 = Refl

-- | Dependent boundary rule at @'I1@.
clientPathPAtI1 ::
    forall (l :: Type) (x :: EvalLine l 'I0) (y :: EvalLine l 'I1) (p :: PathP l x y).
    PathPAt l x y p 'I1 :~: y
clientPathPAtI1 = Refl

-- | Constant dependent path rule: @PathPAt (ConstL a) x x 'ReflPathP i ==> x@.
clientPathPAtRefl ::
    forall (a :: Type) (x :: a) (i :: I).
    PathPAt (ConstL a) x x 'ReflPathP i :~: x
clientPathPAtRefl = Refl

-- | Lifted homogeneous path rule: @PathPAt (ConstL a) x y ('FromPath p) i ==> PathAt a x y p i@.
clientPathPAtFromPath ::
    forall (a :: Type) (x :: a) (y :: a) (p :: Path a x y) (i :: I).
    PathPAt (ConstL a) x y ('FromPath p) i :~: PathAt a x y p i
clientPathPAtFromPath = Refl

-- | Dependent product path rule over @PairL l1 l2@.
clientPathPAtPair ::
    forall
        (l1 :: Type)
        (l2 :: Type)
        (x1 :: EvalLine l1 'I0)
        (y1 :: EvalLine l2 'I0)
        (x2 :: EvalLine l1 'I1)
        (y2 :: EvalLine l2 'I1)
        (p1 :: PathP l1 x1 x2)
        (p2 :: PathP l2 y1 y2)
        (i :: I).
    PathPAt (PairL l1 l2) '(x1, y1) '(x2, y2) ('PairPathP p1 p2) i
        :~: '(PathPAt l1 x1 x2 p1 i, PathPAt l2 y1 y2 p2 i)
clientPathPAtPair = Refl

-- | XTT regularity: @CoeI l r r x ==> x@ for any open line @l@ and endpoint @r@.
clientCoeIRegularity ::
    forall (l :: Type) (r :: I) (x :: EvalLine l r).
    CoeI l r r x :~: x
clientCoeIRegularity = Refl

-- | Constant line coercion: @CoeI (ConstL a) r r' x ==> x@.
clientCoeIConst ::
    forall (a :: Type) (r :: I) (r' :: I) (x :: a).
    CoeI (ConstL a) r r' x :~: x
clientCoeIConst = Refl

-- | Product line coercion distributes over @PairL l1 l2@.
clientCoeIPair ::
    forall
        (l1 :: Type)
        (l2 :: Type)
        (r :: I)
        (r' :: I)
        (x :: EvalLine l1 r)
        (y :: EvalLine l2 r).
    CoeI (PairL l1 l2) r r' '(x, y)
        :~: '(CoeI l1 r r' x, CoeI l2 r r' y)
clientCoeIPair = Refl

-- | Structural 'CoeI' on @MaybeL l@ at @'Just x@.
clientCoeIMaybeJust ::
    forall (l :: Type) (r :: I) (r' :: I) (x :: EvalLine l r).
    CoeI (MaybeL l) r r' ('Just x) :~: 'Just (CoeI l r r' x)
clientCoeIMaybeJust = Refl

-- | Structural 'CoeI' on @ListL l@ at @x ': xs@.
clientCoeIListCons ::
    forall (l :: Type) (r :: I) (r' :: I) (x :: EvalLine l r) (xs :: [EvalLine l r]).
    CoeI (ListL l) r r' (x ': xs) :~: (CoeI l r r' x ': CoeI (ListL l) r r' xs)
clientCoeIListCons = Refl

-- | Term-level 'coePath' across a constant line @ConstL Bool@.
clientCoePathConst :: Bool -> Bool
clientCoePathConst = coePath @(ConstL Bool) @'I0 @'I1

-- | Term-level 'coePath' regularity for any open line @l@ and endpoint @r@.
clientCoePathReg :: forall (l :: Type) (r :: I). EvalLine l r -> EvalLine l r
clientCoePathReg = coePath @l @r @r
