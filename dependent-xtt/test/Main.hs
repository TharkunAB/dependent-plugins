{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.XTT -fplugin-opt=Dependent.Plugin.XTT:strict-total #-}

module Main (main) where

import Control.Exception (ErrorCall (..), TypeError (..), evaluate, try)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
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
    badNoImplicitTransport,
    badNoReflectionTerm,
    badNoReflectionType,
    badNotPathId,
    badPathAtWrongEnd,
    badPathUipDiffEndpoints,
    badStrictTotalUnchecked,
    badXttCoeEndpoints,
 )
import Defs (
    Color (..),
    ListProp (..),
    ListValProp (..),
    MaybeProp (..),
    PairProp (..),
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
    PathP (..),
    castPath,
    coeConst,
    coeEndpoints,
    coeFunL,
    coeListL,
    coeMaybeL,
    coePairL,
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
    substPathSym,
    symPath,
    transPath,
    (.) (..),
    type (:~>:) (..),
 )
import PreludeClient (
    preludeNotNotPath,
    preludeTransport,
    preludeTransportAlias,
    preludeTransportSym,
 )

-- ---------------------------------------------------------------------------
-- 1. Function extensionality, symmetry, and transitivity on Bool and Color
-- ---------------------------------------------------------------------------

notNotPath :: (not . not) :~>: id
notNotPath = funExtPath go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~>: id b
    go True = ReflPath
    go False = ReflPath

flipUnflipPath :: (flipColor . unflipColor) :~>: id
flipUnflipPath = funExtPath go
  where
    go :: foreach (c :: Color) -> (flipColor . unflipColor) c :~>: id c
    go R = ReflPath
    go G = ReflPath
    go B = ReflPath

-- ---------------------------------------------------------------------------
-- 2. Extensional list paths: map id == id and reverse . reverse == id
-- ---------------------------------------------------------------------------

mapIdPath :: forall a. map (id @a) :~>: id
mapIdPath = funExtPath go
  where
    go :: foreach (xs :: [a]) -> map id xs :~>: xs
    go [] = ReflPath
    go (_ : xs) = ConsPath ReflPath (go xs)

shuntInvolPath ::
    forall a.
    foreach (xs :: [a]) (ys :: [a]) ->
    shunt (shunt xs ys) '[] :~>: shunt ys xs
shuntInvolPath [] _ = ReflPath
shuntInvolPath (x : xs) ys = shuntInvolPath xs (x : ys)

revRevPath :: forall a. (reverse @a . reverse @a) :~>: id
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
    forall (a :: Type) (x :: a) (y :: a) (p :: x :~>: y) (q :: x :~>: y).
    p :~: q
uipAbstractPath = pathUip

uipAbstractBare ::
    forall (a :: Type) (x :: a) (y :: a) (p :: x :~>: y) (q :: x :~>: y).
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
uipAbstractPathP = pathPUip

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
    ('ReflPath :: '( 'True, 'False) :~>: '( 'True, 'False))
        :~: 'PairPath 'ReflPath 'ReflPath
uipPairPath = pathUip

uipPairBare ::
    ('ReflPath :: '( 'True, 'False) :~>: '( 'True, 'False))
        :~: 'PairPath 'ReflPath 'ReflPath
uipPairBare = Refl

uipDependentPathP ::
    ('ReflPathP :: PathP (ConstL Bool) 'True 'True)
        :~: 'FromPath 'ReflPath
uipDependentPathP = pathPUip

uipDependentBare ::
    ('ReflPathP :: PathP (ConstL Bool) 'True 'True)
        :~: 'FromPath 'ReflPath
uipDependentBare = Refl

-- ---------------------------------------------------------------------------
-- 5. Reflection-free explicit transport, structural coe, and coePath
-- ---------------------------------------------------------------------------

transportSubst :: Prop (not . not) -> Prop id
transportSubst = substPath notNotPath

transportSubstSym :: Prop id -> Prop (not . not)
transportSubstSym = substPathSym notNotPath

transportListRev :: ListProp (reverse . reverse) -> ListProp id
transportListRev = substPath (revRevPath @Bool)

coeEqualEndpoints :: Bool -> Bool
coeEqualEndpoints = coePath @(EndpointsL Bool Bool) @'I0 @'I1

castAlongTypePath :: forall a b. (a :~>: b) -> a -> b
castAlongTypePath = castPath

coeEndpointsAlong :: forall a b. (a :~>: b) -> EvalLine (EndpointsL a b) 'I0 -> EvalLine (EndpointsL a b) 'I1
coeEndpointsAlong = coeEndpoints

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

assertErrorCall :: String -> a -> IO ()
assertErrorCall label thunk = do
    res <- try @ErrorCall (evaluate thunk)
    case res of
        Left _ -> pure ()
        Right _ ->
            error ("Expected ErrorCall for '" ++ label ++ "', but evaluation succeeded!")

main :: IO ()
main = do
    -- 1. Function extensionality, symPath, transPath, fromEqPath + Prelude client
    () <- case happlyPath notNotPath True of ReflPath -> pure ()
    () <- case happlyPath notNotPath False of ReflPath -> pure ()
    () <- case happlyPath preludeNotNotPath True of ReflPath -> pure ()
    () <- case symPath (transPath (reflPath :: 'True :~>: 'True) (fromEqPath (Refl @'True))) of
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
    assert "castAlongTypePath" (castAlongTypePath (ReflPath :: Bool :~>: Bool) True == True)
    assert "coeEndpointsAlong" (coeEndpointsAlong (ReflPath :: Bool :~>: Bool) False == False)
    assert "coeConst" (coeConst @Bool @'I0 @'I1 True == True)
    assert "coePairL" (coePairL @(ConstL Bool) @(ConstL Nat) @'I0 @'I1 coeConst coeConst (True, Zero) == (True, Zero))
    assert "coeMaybeL" (coeMaybeL @(ConstL Bool) @'I0 @'I1 coeConst (Just False) == Just False)
    assert "coeListL" (coeListL @(ConstL Bool) @'I0 @'I1 coeConst [True, False] == [True, False])
    assert "coeFunL" (coeFunL @(ConstL Bool) @(ConstL Bool) @'I0 @'I1 coeConst coeConst not True == False)

    -- 4. Boundary-sensitive exactness / UIP (abstract, concrete, explicit, bare)
    () <- case uipAbstractPath @Bool @'True @'True @'ReflPath @'ReflPath of Refl -> pure ()
    () <- case uipAbstractBare @Bool @'True @'True @'ReflPath @'ReflPath of Refl -> pure ()
    () <- case uipAbstractPathP @(ConstL Bool) @'True @'True @'ReflPathP @'ReflPathP of Refl -> pure ()
    () <- case uipAbstractPathPBare @(ConstL Bool) @'True @'True @'ReflPathP @'ReflPathP of Refl -> pure ()
    _ <- evaluate uipPairPath
    _ <- evaluate uipPairBare
    _ <- evaluate uipDependentPathP
    _ <- evaluate uipDependentBare

    -- 5. Reflection-free explicit transport (including Prelude client)
    assert "transportSubst preserves payload" (unProp (transportSubst (MkProp 42)) == 42)
    assert "transportSubstSym preserves payload" (unProp (transportSubstSym (MkProp 43)) == 43)
    assert "transportListRev preserves payload" (unListProp (transportListRev (MkListProp 123)) == 123)
    assert "preludeTransport preserves payload" (unProp (preludeTransport (MkProp 55)) == 55)
    assert "preludeTransportSym preserves payload" (unProp (preludeTransportSym (MkProp 56)) == 56)
    assert "preludeTransportAlias preserves payload" (unProp (preludeTransportAlias preludeNotNotPath (MkProp 57)) == 57)

    -- 6. Deep strictness soundness: flat and nested divergent fake paths fail safely (no segfault!)
    assertErrorCall "strict fake path" (castPath (error "fake path" :: Bool :~>: Int) True)
    assertErrorCall
        "deep strict fake PairPath (both bottom)"
        ( substPath
            (PairPath (error "boom1") (error "boom2") :: '( 'True, 'False) :~>: '( 'False, 'True))
            (MkPairProp 1) ::
            PairProp '( 'False, 'True)
        )
    assertErrorCall
        "deep strict fake PairPath (2nd component bottom)"
        ( substPath
            (PairPath ReflPath (error "boom2") :: '( 'True, 'False) :~>: '( 'True, 'True))
            (MkPairProp 2) ::
            PairProp '( 'True, 'True)
        )
    assertErrorCall
        "deep strict fake JustPath"
        ( substPath
            (JustPath (error "just-boom") :: 'Just 'True :~>: 'Just 'False)
            (MkMaybeProp 3) ::
            MaybeProp ('Just 'False)
        )
    assertErrorCall
        "deep strict fake ConsPath"
        ( substPath
            ( ConsPath ReflPath (ConsPath (error "cons-boom") ReflPath) ::
                '[ 'True, 'False] :~>: '[ 'True, 'True]
            )
            (MkListValProp 4) ::
            ListValProp '[ 'True, 'True]
        )

    -- 7. Negative controls (all 10 deferred type errors must fire, including 3 reflection-free checks!)
    assertDeferredTypeError "badBoolPath" badBoolPath
    assertDeferredTypeError "badNotPathId" (happlyPath badNotPathId True)
    assertDeferredTypeError "badPathAtWrongEnd" badPathAtWrongEnd
    assertDeferredTypeError "badCoeITarget" badCoeITarget
    assertDeferredTypeError "badXttCoeEndpoints" (badXttCoeEndpoints True)
    assertDeferredTypeError "badPathUipDiffEndpoints" badPathUipDiffEndpoints
    assertDeferredTypeError "badStrictTotalUnchecked" (badStrictTotalUnchecked (MkProp 1))
    assertDeferredTypeError "badNoReflectionTerm" (badNoReflectionTerm notNotPath)
    assertDeferredTypeError "badNoReflectionType" (badNoReflectionType notNotPath)
    assertDeferredTypeError "badNoImplicitTransport" (badNoImplicitTransport notNotPath (MkProp 1))

    putStrLn "dependent-xtt-test: ALL PASSED (40 positive + 5 strictness + 10 negative controls)"
