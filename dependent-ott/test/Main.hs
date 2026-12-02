{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT -fplugin-opt=Dependent.Plugin.OTT:strict-total #-}

module Main (main) where

import Control.Exception (ErrorCall (..), TypeError (..), evaluate, try)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (U)
import Prelude (
    Bool (..),
    Char,
    Either (..),
    IO,
    Int,
    Maybe (..),
    Ordering,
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
    clientCoeEitherLeft,
    clientCoeEitherRight,
    clientCoeGroundBool,
    clientCoeGroundNat,
    clientCoeListCons,
    clientCoeMaybeJust,
    clientCoePair,
    clientCohReflBool,
    clientColorBoxEq,
    clientHeqReflBool,
    clientTermCoe,
 )
import DeferredNegatives (
    badBoolEq,
    badCoeTarget,
    badColorNeq,
    badNoImplicitTransport,
    badNoOpenRegularity,
    badNoReflectionTerm,
    badNoReflectionType,
    badNotEqId,
    badStrictTotalUnchecked,
    badTypeNeq,
 )
import Defs (
    Box (..),
    Color (..),
    ListProp (..),
    Prop (..),
    Tagged (..),
    flipColor (..),
    unflipColor (..),
 )
import Dependent.OTT (
    Coe,
    HEq (..),
    HasObsEq (..),
    Nat (..),
    ObsEqRep,
    ObsIso (..),
    Void,
    castObs,
    coe,
    coeEither,
    coeFun,
    coeList,
    coeMaybe,
    coePair,
    funext,
    happly,
    id (..),
    map (..),
    not (..),
    obsIsoRefl,
    obsIsoSym,
    obsUip,
    reverse (..),
    shunt (..),
    substObs,
    substObsSym,
    (.) (..),
    type (:~=:) (..),
 )
import PreludeClient (
    preludeNotNotId,
    preludeTransport,
    preludeTransportAlias,
    preludeTransportSym,
 )

-- ---------------------------------------------------------------------------
-- 1. Function extensionality and observational isomorphisms on Bool
-- ---------------------------------------------------------------------------

notNotEqId :: (not . not) :~=: id
notNotEqId = funext go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~=: id b
    go True = MkObsEq ()
    go False = MkObsEq ()

notSelfIso :: ObsIso Bool Bool
notSelfIso = MkObsIso not not notNotEqId notNotEqId

-- ---------------------------------------------------------------------------
-- 2. Extensional list laws: map id == id and reverse . reverse == id
-- ---------------------------------------------------------------------------

mapIdEqId ::
    forall a.
    (HasObsEq a) =>
    map (id @a) :~=: id
mapIdEqId = funext go
  where
    go :: foreach (xs :: [a]) -> map id xs :~=: xs
    go [] = MkObsEq ()
    go (x : xs) = MkObsEq (obsRefl x, go xs)

shuntInvol ::
    forall a.
    (HasObsEq a) =>
    foreach (xs :: [a]) (ys :: [a]) ->
    shunt (shunt xs ys) '[] :~=: shunt ys xs
shuntInvol [] ys = obsRefl (shunt ys [])
shuntInvol (x : xs) ys = shuntInvol xs (x : ys)

revRevEqId ::
    forall a.
    (HasObsEq a) =>
    (reverse @a . reverse @a) :~=: id
revRevEqId = funext (\xs -> shuntInvol xs [])

reverseSelfIso :: forall a. (HasObsEq a) => ObsIso [a] [a]
reverseSelfIso =
    let pf = revRevEqId @a
     in MkObsIso reverse reverse pf pf

-- ---------------------------------------------------------------------------
-- 3. Automatic user-ADT, Type, and Coe reduction via typeEvalPlugin
-- ---------------------------------------------------------------------------

colorSame :: 'R :~=: 'R
colorSame = MkObsEq ()

colorDiffVoid :: ('R :~=: 'G) -> Void
colorDiffVoid (MkObsEq v) = v

boxSame :: 'MkBox 'True 'False :~=: 'MkBox 'True 'False
boxSame = MkObsEq (MkObsEq (), MkObsEq ())

taggedSame ::
    ('TagRight ('Succ 'Zero) :: Tagged Bool Nat)
        :~=: 'TagRight ('Succ 'Zero)
taggedSame = MkObsEq (MkObsEq (MkObsEq ()))

taggedDiffVoid ::
    (('TagLeft 'True :: Tagged Bool Nat) :~=: 'TagRight 'Zero) ->
    Void
taggedDiffVoid (MkObsEq v) = v

typeSame :: Maybe Bool :~=: Maybe Bool
typeSame = MkObsEq (MkObsEq ())

typeArrowSame :: (Bool %U -> Nat) :~=: (Bool %U -> Nat)
typeArrowSame = MkObsEq (MkObsEq (), MkObsEq ())

typeDiffVoid :: (Bool :~=: Ordering) -> Void
typeDiffVoid (MkObsEq v) = v

coeMaybeNothing ::
    forall (a :: Type) (b :: Type) (p :: Maybe a :~=: Maybe b).
    Coe p 'Nothing :~: 'Nothing
coeMaybeNothing = Refl

coeListNil ::
    forall (a :: Type) (b :: Type) (p :: [a] :~=: [b]).
    Coe p '[] :~: '[]
coeListNil = Refl

flipUnflipEqId :: (flipColor . unflipColor) :~=: id
flipUnflipEqId = funext go
  where
    go :: foreach (c :: Color) -> (flipColor . unflipColor) c :~=: id c
    go R = MkObsEq ()
    go G = MkObsEq ()
    go B = MkObsEq ()

unflipFlipEqId :: (unflipColor . flipColor) :~=: id
unflipFlipEqId = funext go
  where
    go :: foreach (c :: Color) -> (unflipColor . flipColor) c :~=: id c
    go R = MkObsEq ()
    go G = MkObsEq ()
    go B = MkObsEq ()

colorFlipIso :: ObsIso Color Color
colorFlipIso = MkObsIso flipColor unflipColor flipUnflipEqId unflipFlipEqId

-- ---------------------------------------------------------------------------
-- 4. Reflection-free explicit transport, structural coe, and broadened SProp UIP
-- ---------------------------------------------------------------------------

transportSubst :: Prop (not . not) -> Prop id
transportSubst = substObs notNotEqId

transportSubstSym :: Prop id -> Prop (not . not)
transportSubstSym = substObsSym notNotEqId

transportListRev :: ListProp (reverse . reverse) -> ListProp id
transportListRev = substObs (revRevEqId @Bool)

coeGivenType :: forall a b. (a :~=: b) -> a -> b
coeGivenType = coe

castGivenType :: forall a b. (a :~=: b) -> a -> b
castGivenType = castObs

uipBoolTrue ::
    ('MkObsEq '() :: 'True :~=: 'True)
        :~: ('MkObsEq '() :: 'True :~=: 'True)
uipBoolTrue = obsUip

uipBareObsEq ::
    forall (a :: Type) (x :: a) (y :: a) (p :: x :~=: y) (q :: x :~=: y).
    p :~: q
uipBareObsEq = Refl

uipBareVoid :: forall (v1 :: Void) (v2 :: Void). v1 :~: v2
uipBareVoid = Refl

uipBareUnit :: forall (u1 :: ()) (u2 :: ()). u1 :~: u2
uipBareUnit = Refl

uipBareObsEqRep ::
    forall (a :: Type) (x :: a) (y :: a) (r1 :: ObsEqRep a x y) (r2 :: ObsEqRep a x y).
    r1 :~: r2
uipBareObsEqRep = Refl

uipBareTupleObs ::
    forall
        (a :: Type)
        (b :: Type)
        (x :: a)
        (y :: a)
        (u :: b)
        (v :: b)
        (p1 :: (x :~=: y, u :~=: v))
        (p2 :: (x :~=: y, u :~=: v)).
    p1 :~: p2
uipBareTupleObs = Refl

uipBareFunObs ::
    forall
        (a :: Type)
        (b :: Type)
        (x :: b)
        (y :: b)
        (h1 :: a %U -> (x :~=: y))
        (h2 :: a %U -> (x :~=: y)).
    h1 :~: h2
uipBareFunObs = Refl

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
    -- 1. Bool funext + ObsIso + HasObsEq + Prelude client
    () <- case happly notNotEqId True of MkObsEq () -> pure ()
    () <- case happly notNotEqId False of MkObsEq () -> pure ()
    () <- case happly preludeNotNotId True of MkObsEq () -> pure ()
    () <- case obsSym True True (obsTrans True True True (obsRefl True) (obsRefl True)) of
        MkObsEq () -> pure ()
    case obsIsoSym notSelfIso of
        MkObsIso f g _ _ ->
            assert "notSelfIso round-trip" (f (g True) == True && f (g False) == False)
    case obsIsoRefl @Nat of
        MkObsIso f g _ _ ->
            assert "obsIsoRefl Nat" (f (g (Succ Zero)) == Succ Zero)

    -- 2. List extensional laws
    () <- case happly (mapIdEqId @Bool) [] of MkObsEq () -> pure ()
    () <- case happly (revRevEqId @Bool) [True, False] of
        MkObsEq (MkObsEq (), MkObsEq (MkObsEq (), MkObsEq ())) -> pure ()
    case reverseSelfIso @Bool of
        MkObsIso f g _ _ ->
            assert "reverseSelfIso round-trip" (f (g [True, False, True]) == [True, False, True])

    -- 3. Automatic user-ADT, Type, Coe (ground + Pair/Maybe/List/Either), and HEq
    () <- case colorSame of MkObsEq () -> pure ()
    () <- case boxSame of MkObsEq (MkObsEq (), MkObsEq ()) -> pure ()
    () <- case taggedSame of MkObsEq (MkObsEq (MkObsEq ())) -> pure ()
    () <- case typeSame of MkObsEq (MkObsEq ()) -> pure ()
    () <- case typeArrowSame of MkObsEq (MkObsEq (), MkObsEq ()) -> pure ()
    () <- case clientColorBoxEq of MkObsEq (MkObsEq (), MkObsEq ()) -> pure ()
    () <- case clientCoeGroundBool @('MkObsEq '()) @'True of Refl -> pure ()
    () <- case clientCoeGroundNat @('MkObsEq '()) @'Zero of Refl -> pure ()
    () <- case clientCoePair @Bool @Nat @Bool @Nat @('MkObsEq '( 'MkObsEq '(), 'MkObsEq '())) @'True @'Zero of Refl -> pure ()
    () <- case clientCoeMaybeJust @Bool @Bool @('MkObsEq ('MkObsEq '())) @'True of Refl -> pure ()
    () <- case clientCoeListCons @Bool @Bool @('MkObsEq ('MkObsEq '())) @'True @'[] of Refl -> pure ()
    () <- case clientCoeEitherLeft @Bool @Nat @Bool @Nat @('MkObsEq '( 'MkObsEq '(), 'MkObsEq '())) @'True of Refl -> pure ()
    () <- case clientCoeEitherRight @Bool @Nat @Bool @Nat @('MkObsEq '( 'MkObsEq '(), 'MkObsEq '())) @'Zero of Refl -> pure ()
    () <- case coeMaybeNothing @Bool @Bool @('MkObsEq ('MkObsEq '())) of Refl -> pure ()
    () <- case coeListNil @Bool @Bool @('MkObsEq ('MkObsEq '())) of Refl -> pure ()
    () <- case clientCohReflBool @('MkObsEq '()) True of MkObsEq () -> pure ()
    () <- case clientHeqReflBool @('MkObsEq '()) True of MkHEq (MkObsEq ()) -> pure ()
    assert "clientTermCoe" (clientTermCoe True == True)
    let _checkVoid1 = colorDiffVoid
        _checkVoid2 = taggedDiffVoid
        _checkVoid3 = typeDiffVoid
    case colorFlipIso of
        MkObsIso f g _ _ ->
            assert "colorFlipIso round-trip" (f (g R) == R && f (g G) == G && f (g B) == B)

    -- 4. Reflection-free explicit transport, structural coe, and broadened SProp UIP
    assert "transportSubst preserves payload" (unProp (transportSubst (MkProp 42)) == 42)
    assert "transportSubstSym preserves payload" (unProp (transportSubstSym (MkProp 43)) == 43)
    assert "transportListRev preserves payload" (unListProp (transportListRev (MkListProp 123)) == 123)
    assert "preludeTransport preserves payload" (unProp (preludeTransport (MkProp 55)) == 55)
    assert "preludeTransportSym preserves payload" (unProp (preludeTransportSym (MkProp 56)) == 56)
    assert "preludeTransportAlias preserves payload" (unProp (preludeTransportAlias preludeNotNotId (MkProp 57)) == 57)
    let boolEq = MkObsEq () :: Bool :~=: Bool
        natEq = MkObsEq () :: Nat :~=: Nat
    assert "coeGivenType Bool" (coeGivenType boolEq False == False)
    assert "castGivenType Bool" (castGivenType boolEq True == True)
    assert "coePair" (coePair boolEq natEq (True, Succ Zero) == (True, Succ Zero))
    assert "coeMaybe Nothing" (coeMaybe boolEq Nothing == Nothing)
    assert "coeMaybe Just" (coeMaybe boolEq (Just False) == Just False)
    assert "coeList" (coeList boolEq [True, False] == [True, False])
    assert "coeEither Left" (coeEither boolEq natEq (Left True) == Left True)
    assert "coeEither Right" (coeEither boolEq natEq (Right Zero) == Right Zero)
    assert "coeFun" (coeFun boolEq boolEq not True == False)
    () <- case uipBoolTrue of Refl -> pure ()
    () <- case uipBareObsEq @Bool @'True @'True @('MkObsEq '()) @('MkObsEq '()) of Refl -> pure ()
    () <- case uipBareUnit @'() @'() of Refl -> pure ()
    () <- case uipBareObsEqRep @Bool @'True @'True @'() @'() of Refl -> pure ()
    () <- case uipBareTupleObs @Bool @Nat @'True @'True @'Zero @'Zero @'( 'MkObsEq '(), 'MkObsEq '()) @'( 'MkObsEq '(), 'MkObsEq '()) of
        Refl -> pure ()
    let _checkVoidUip = uipBareVoid
        _checkFunUip = uipBareFunObs

    -- 5. Deep strictness soundness: flat and nested divergent fake proofs fail safely (no segfault!)
    assertErrorCall "strict fake ground proof" (coe (error "fake proof" :: Bool :~=: Ordering) True)
    assertErrorCall
        "deep strict fake pair proof (both bottom)"
        (coe (MkObsEq (error "boom1", error "boom2") :: (Int, Bool) :~=: (Bool, Int)) (1 :: Int, True))
    assertErrorCall
        "deep strict fake pair proof (2nd component bottom)"
        (coe (MkObsEq (MkObsEq (), error "boom2") :: (Int, Bool) :~=: (Int, Char)) (1 :: Int, True))
    assertErrorCall
        "deep strict fake nested Maybe (Int, Bool) proof"
        ( coe
            (MkObsEq (MkObsEq (error "deep1", error "deep2")) :: Maybe (Int, Bool) :~=: Maybe (Bool, Int))
            (Just (1 :: Int, True))
        )

    -- 6. Negative controls (all 10 deferred type errors must fire)
    assertDeferredTypeError "badBoolEq" badBoolEq
    assertDeferredTypeError "badNotEqId" (happly badNotEqId True)
    assertDeferredTypeError "badColorNeq" badColorNeq
    assertDeferredTypeError "badTypeNeq" badTypeNeq
    assertDeferredTypeError "badCoeTarget" (badCoeTarget @('MkObsEq '()))
    assertDeferredTypeError "badNoOpenRegularity" (badNoOpenRegularity @Bool @('MkObsEq '()) @'True)
    assertDeferredTypeError "badStrictTotalUnchecked" (badStrictTotalUnchecked (MkProp 1))
    assertDeferredTypeError "badNoReflectionTerm" (badNoReflectionTerm notNotEqId)
    assertDeferredTypeError "badNoReflectionType" (badNoReflectionType notNotEqId)
    assertDeferredTypeError "badNoImplicitTransport" (badNoImplicitTransport notNotEqId (MkProp 1))

    putStrLn "dependent-ott-test: ALL PASSED (35 positive + 4 strictness + 10 negative controls)"
