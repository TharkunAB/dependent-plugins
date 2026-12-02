{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.XTT -fplugin-opt=Dependent.Plugin.XTT:strict-total #-}

module Main (main) where

import Control.Exception (TypeError (..), evaluate, try)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (U)
import Prelude (
    Bool (..),
    Either (..),
    IO,
    Int,
    Maybe (..),
    String,
    error,
    null,
    otherwise,
    pure,
    putStrLn,
    (&&),
    (++),
    (==),
 )

import Client (
    clientCoeIConst,
    clientCoeIListCons,
    clientCoeIMaybeJust,
    clientCoeIPair,
    clientCoeIRegularity,
    clientCoePathConst,
    clientCoePathReg,
    clientPathAtI0,
    clientPathAtI1,
    clientPathAtPair,
    clientPathAtRefl,
    clientPathPAtFromPath,
    clientPathPAtI0,
    clientPathPAtI1,
    clientPathPAtPair,
    clientPathPAtRefl,
 )
import DeferredNegatives (
    badBoolPath,
    badCoeITarget,
    badNotPathId,
    badPathAtWrongEnd,
    badPathUipDiffEndpoints,
    badStrictTotalUnchecked,
    badTransportWithoutGiven,
    badXttCoeEndpoints,
 )
import Defs (
    Color (..),
    ListProp (..),
    Prop (..),
    flipColor (..),
    unflipColor (..),
 )
import Dependent.XTT (
    CoeI,
    ConstL,
    EndpointsL,
    EvalLine,
    I (..),
    ListL,
    MaybeL,
    Nat (..),
    Path (..),
    PathP (..),
    castPath,
    coePath,
    fromEqPath,
    funExtPath,
    happlyPath,
    id (..),
    map (..),
    not (..),
    pathPUip,
    pathUip,
    reflPath,
    reverse (..),
    shunt (..),
    substPath,
    symPath,
    transPath,
    withPath,
    (.) (..),
 )

-- ---------------------------------------------------------------------------
-- 1. Function extensionality, symmetry, and transitivity on Bool and Color
-- ---------------------------------------------------------------------------

notNotPath :: Path (Bool %U -> Bool) (not . not) id
notNotPath = funExtPath go
  where
    go :: foreach (b :: Bool) -> Path Bool ((not . not) b) (id b)
    go True = ReflPath
    go False = ReflPath

flipUnflipPath :: Path (Color %U -> Color) (flipColor . unflipColor) id
flipUnflipPath = funExtPath go
  where
    go :: foreach (c :: Color) -> Path Color ((flipColor . unflipColor) c) (id c)
    go R = ReflPath
    go G = ReflPath
    go B = ReflPath

-- ---------------------------------------------------------------------------
-- 2. Extensional list paths: map id == id and reverse . reverse == id
-- ---------------------------------------------------------------------------

mapIdPath :: forall a. Path ([a] %U -> [a]) (map id) id
mapIdPath = funExtPath go
  where
    go :: foreach (xs :: [a]) -> Path [a] (map id xs) xs
    go [] = ReflPath
    go (_ : xs) = ConsPath ReflPath (go xs)

shuntInvolPath ::
    forall a.
    foreach (xs :: [a]) (ys :: [a]) ->
    Path [a] (shunt (shunt xs ys) '[]) (shunt ys xs)
shuntInvolPath [] _ = ReflPath
shuntInvolPath (x : xs) ys = shuntInvolPath xs (x : ys)

revRevPath :: forall a. Path ([a] %U -> [a]) (reverse . reverse) id
revRevPath = funExtPath (\xs -> shuntInvolPath xs [])

-- ---------------------------------------------------------------------------
-- 3. Type-level CoeI on non-constant EndpointsL, MaybeL Nothing, ListL Nil
-- ---------------------------------------------------------------------------

coeIEndpointsReg ::
    forall (r :: I) (x :: EvalLine (EndpointsL Bool Int) r).
    CoeI (EndpointsL Bool Int) r r x :~: x
coeIEndpointsReg = Refl

coeIMaybeNothing ::
    forall (l :: Type) (r :: I) (r' :: I).
    CoeI (MaybeL l) r r' 'Nothing :~: 'Nothing
coeIMaybeNothing = Refl

coeIListNil ::
    forall (l :: Type) (r :: I) (r' :: I).
    CoeI (ListL l) r r' '[] :~: '[]
coeIListNil = Refl

-- ---------------------------------------------------------------------------
-- 4. Boundary-sensitive exactness / UIP (abstract, concrete, explicit, bare)
-- ---------------------------------------------------------------------------

uipAbstractPath ::
    forall (a :: Type) (x :: a) (y :: a) (p :: Path a x y) (q :: Path a x y).
    p :~: q
uipAbstractPath = pathUip @a @x @y @p @q

uipAbstractBare ::
    forall (a :: Type) (x :: a) (y :: a) (p :: Path a x y) (q :: Path a x y).
    p :~: q
uipAbstractBare = Refl

uipAbstractPathP ::
    forall
        (l :: Type)
        (x :: EvalLine l 'I0)
        (y :: EvalLine l 'I1)
        (p :: PathP l x y)
        (q :: PathP l x y).
    p :~: q
uipAbstractPathP = pathPUip @l @x @y @p @q

uipAbstractPathPBare ::
    forall
        (l :: Type)
        (x :: EvalLine l 'I0)
        (y :: EvalLine l 'I1)
        (p :: PathP l x y)
        (q :: PathP l x y).
    p :~: q
uipAbstractPathPBare = Refl

uipPairPath ::
    ('ReflPath :: Path (Bool, Bool) '( 'True, 'False) '( 'True, 'False))
        :~: ('PairPath 'ReflPath 'ReflPath :: Path (Bool, Bool) '( 'True, 'False) '( 'True, 'False))
uipPairPath =
    pathUip
        @(Bool, Bool)
        @'( 'True, 'False)
        @'( 'True, 'False)
        @'ReflPath
        @('PairPath 'ReflPath 'ReflPath)

uipPairBare ::
    ('ReflPath :: Path (Bool, Bool) '( 'True, 'False) '( 'True, 'False))
        :~: ('PairPath 'ReflPath 'ReflPath :: Path (Bool, Bool) '( 'True, 'False) '( 'True, 'False))
uipPairBare = Refl

uipDependentPathP ::
    ('ReflPathP :: PathP (ConstL Bool) 'True 'True)
        :~: ('FromPath 'ReflPath :: PathP (ConstL Bool) 'True 'True)
uipDependentPathP =
    pathPUip
        @(ConstL Bool)
        @'True
        @'True
        @'ReflPathP
        @('FromPath 'ReflPath)

uipDependentBare ::
    ('ReflPathP :: PathP (ConstL Bool) 'True 'True)
        :~: ('FromPath 'ReflPath :: PathP (ConstL Bool) 'True 'True)
uipDependentBare = Refl

-- ---------------------------------------------------------------------------
-- 5. Totality-gated transport (substPath, bare, castPath) and coePath
-- ---------------------------------------------------------------------------

transportSubst :: Prop (not . not) -> Prop id
transportSubst px =
    withPath notNotPath (substPath @(Bool %U -> Bool) @Prop @(not . not) @id px)

transportBare :: Prop (not . not) -> Prop id
transportBare px = withPath notNotPath px

transportSymCast :: Prop id -> Prop (not . not)
transportSymCast px =
    withPath notNotPath (castPath @(Bool %U -> Bool) @Prop @id @(not . not) px)

transportListRev :: ListProp (reverse . reverse) -> ListProp id
transportListRev px =
    withPath
        (revRevPath @Bool)
        (substPath @([Bool] %U -> [Bool]) @ListProp @(reverse . reverse) @id px)

coeEqualEndpoints :: Bool -> Bool
coeEqualEndpoints = coePath @(EndpointsL Bool Bool) @'I0 @'I1

-- ---------------------------------------------------------------------------
-- Runtime harness
-- ---------------------------------------------------------------------------

assert :: String -> Bool -> IO ()
assert label ok
    | ok = pure ()
    | otherwise = error ("Assertion failed: " ++ label)

assertDeferredTypeError :: String -> a -> IO ()
assertDeferredTypeError label thunk = do
    res <- try @TypeError (evaluate thunk)
    case res of
        Left (TypeError msg) ->
            assert (label ++ " non-empty message") (not (null msg))
        Right _ ->
            error ("Expected deferred TypeError for '" ++ label ++ "', but evaluation succeeded!")

main :: IO ()
main = do
    -- 1. Function extensionality, symPath, transPath, fromEqPath
    () <- case happlyPath notNotPath True of ReflPath -> pure ()
    () <- case happlyPath notNotPath False of ReflPath -> pure ()
    () <- case symPath (transPath (reflPath @Bool @'True) (fromEqPath (Refl @'True))) of
        ReflPath -> pure ()
    () <- case happlyPath (symPath notNotPath) True of ReflPath -> pure ()
    () <- case happlyPath flipUnflipPath R of ReflPath -> pure ()
    () <- case happlyPath flipUnflipPath G of ReflPath -> pure ()
    () <- case happlyPath flipUnflipPath B of ReflPath -> pure ()

    -- 2. List extensional paths
    () <- case happlyPath (mapIdPath @Nat) [Zero, Succ Zero] of
        ConsPath ReflPath (ConsPath ReflPath ReflPath) -> pure ()
        _ -> error "unexpected mapIdPath shape"
    () <- case happlyPath (revRevPath @Bool) [True, False] of
        ReflPath -> pure ()
        ConsPath _ _ -> pure ()

    -- 3. Separate-module typeEvalPlugin checks: PathAt, PathPAt, CoeI, coePath
    () <- case clientPathAtI0 @Bool @'True @'True @'ReflPath of Refl -> pure ()
    () <- case clientPathAtI1 @Bool @'True @'True @'ReflPath of Refl -> pure ()
    () <- case clientPathAtRefl @Bool @'True @'I0 of Refl -> pure ()
    () <- case clientPathAtPair @Bool @Nat @'True @'Zero @'True @'Zero @'ReflPath @'ReflPath @'I1 of
        Refl -> pure ()
    () <- case clientPathPAtI0 @(ConstL Bool) @'True @'True @'ReflPathP of Refl -> pure ()
    () <- case clientPathPAtI1 @(ConstL Bool) @'True @'True @'ReflPathP of Refl -> pure ()
    () <- case clientPathPAtRefl @Bool @'True @'I0 of Refl -> pure ()
    () <- case clientPathPAtFromPath @Bool @'True @'True @'ReflPath @'I1 of Refl -> pure ()
    () <- case clientPathPAtPair @(ConstL Bool) @(ConstL Nat) @'True @'Zero @'True @'Zero @'ReflPathP @'ReflPathP @'I0 of
        Refl -> pure ()
    () <- case clientCoeIRegularity @(ConstL Bool) @'I0 @'True of Refl -> pure ()
    () <- case clientCoeIConst @Bool @'I0 @'I1 @'True of Refl -> pure ()
    () <- case clientCoeIPair @(ConstL Bool) @(ConstL Nat) @'I0 @'I1 @'True @'Zero of Refl -> pure ()
    () <- case clientCoeIMaybeJust @(ConstL Bool) @'I0 @'I1 @'True of Refl -> pure ()
    () <- case clientCoeIListCons @(ConstL Bool) @'I0 @'I1 @'True @'[] of Refl -> pure ()
    () <- case coeIEndpointsReg @'I0 @'True of Refl -> pure ()
    () <- case coeIMaybeNothing @(ConstL Bool) @'I0 @'I1 of Refl -> pure ()
    () <- case coeIListNil @(ConstL Bool) @'I0 @'I1 of Refl -> pure ()
    assert "clientCoePathConst" (clientCoePathConst True == True && clientCoePathConst False == False)
    assert "clientCoePathReg" (clientCoePathReg @(EndpointsL Bool Int) @'I0 True == True)
    assert "coeEqualEndpoints" (coeEqualEndpoints False == False)

    -- 4. Boundary-sensitive exactness / UIP (abstract, concrete, explicit, bare)
    () <- case uipAbstractPath @Bool @'True @'True @'ReflPath @'ReflPath of Refl -> pure ()
    () <- case uipAbstractBare @Bool @'True @'True @'ReflPath @'ReflPath of Refl -> pure ()
    () <- case uipAbstractPathP @(ConstL Bool) @'True @'True @'ReflPathP @'ReflPathP of Refl -> pure ()
    () <- case uipAbstractPathPBare @(ConstL Bool) @'True @'True @'ReflPathP @'ReflPathP of Refl -> pure ()
    _ <- evaluate uipPairPath
    _ <- evaluate uipPairBare
    _ <- evaluate uipDependentPathP
    _ <- evaluate uipDependentBare

    -- 5. Totality-gated transport (substPath, bare, castPath, list rev)
    assert "transportSubst preserves payload" (unProp (transportSubst (MkProp 42)) == 42)
    assert "transportBare preserves payload" (unProp (transportBare (MkProp 77)) == 77)
    assert "transportSymCast preserves payload" (unProp (transportSymCast (MkProp 99)) == 99)
    assert "transportListRev preserves payload" (unListProp (transportListRev (MkListProp 123)) == 123)

    -- 6. Negative controls (all 8 deferred type errors must fire)
    assertDeferredTypeError "badBoolPath" badBoolPath
    assertDeferredTypeError "badNotPathId" (happlyPath badNotPathId True)
    assertDeferredTypeError "badPathAtWrongEnd" badPathAtWrongEnd
    assertDeferredTypeError "badCoeITarget" badCoeITarget
    assertDeferredTypeError "badXttCoeEndpoints" (badXttCoeEndpoints True)
    assertDeferredTypeError "badPathUipDiffEndpoints" badPathUipDiffEndpoints
    assertDeferredTypeError "badTransportWithoutGiven" (badTransportWithoutGiven (MkProp 1))
    assertDeferredTypeError "badStrictTotalUnchecked" (badStrictTotalUnchecked (MkProp 1))

    putStrLn "dependent-xtt-test: ALL PASSED (30 positive + 8 negative controls)"
