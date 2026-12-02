{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT -fplugin-opt=Dependent.Plugin.OTT:strict-total #-}

module Main (main) where

import Control.Exception (TypeError (..), evaluate, try)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (U)
import Prelude (
    Bool (..),
    Either (..),
    IO,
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
    clientCoeListCons,
    clientCoeMaybeJust,
    clientCoePair,
    clientCoeRegularity,
    clientCohRefl,
    clientColorBoxEq,
    clientTermCoe,
 )
import DeferredNegatives (
    badBoolEq,
    badCoeTarget,
    badColorNeq,
    badNotEqId,
    badStrictTotalUnchecked,
    badTransportWithoutGiven,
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
    HasObsEq (..),
    Nat (..),
    ObsEq (..),
    ObsIso (..),
    Void,
    castObs,
    coe,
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
    withObsEq,
    (.) (..),
 )

-- ---------------------------------------------------------------------------
-- 1. Function extensionality and observational isomorphisms on Bool
-- ---------------------------------------------------------------------------

notNotEqId :: ObsEq (Bool %U -> Bool) (not . not) id
notNotEqId = funext go
  where
    go :: foreach (b :: Bool) -> ObsEq Bool ((not . not) b) (id b)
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
    ObsEq ([a] %U -> [a]) (map id) id
mapIdEqId = funext go
  where
    go :: foreach (xs :: [a]) -> ObsEq [a] (map id xs) xs
    go [] = MkObsEq ()
    go (x : xs) = MkObsEq (obsRefl x, go xs)

shuntInvol ::
    forall a.
    (HasObsEq a) =>
    foreach (xs :: [a]) (ys :: [a]) ->
    ObsEq [a] (shunt (shunt xs ys) '[]) (shunt ys xs)
shuntInvol [] ys = obsRefl (shunt ys [])
shuntInvol (x : xs) ys = shuntInvol xs (x : ys)

revRevEqId ::
    forall a.
    (HasObsEq a) =>
    ObsEq ([a] %U -> [a]) (reverse . reverse) id
revRevEqId = funext (\xs -> shuntInvol xs [])

reverseSelfIso :: forall a. (HasObsEq a) => ObsIso [a] [a]
reverseSelfIso =
    let pf = revRevEqId @a
     in MkObsIso reverse reverse pf pf

-- ---------------------------------------------------------------------------
-- 3. Automatic user-ADT, ObsEq Type, and Coe reduction via typeEvalPlugin
-- ---------------------------------------------------------------------------

colorSame :: ObsEq Color 'R 'R
colorSame = MkObsEq ()

colorDiffVoid :: ObsEq Color 'R 'G -> Void
colorDiffVoid (MkObsEq v) = v

boxSame :: ObsEq (Box Bool) ('MkBox 'True 'False) ('MkBox 'True 'False)
boxSame = MkObsEq (MkObsEq (), MkObsEq ())

taggedSame :: ObsEq (Tagged Bool Nat) ('TagRight ('Succ 'Zero)) ('TagRight ('Succ 'Zero))
taggedSame = MkObsEq (MkObsEq (MkObsEq ()))

taggedDiffVoid :: ObsEq (Tagged Bool Nat) ('TagLeft 'True) ('TagRight 'Zero) -> Void
taggedDiffVoid (MkObsEq v) = v

typeSame :: ObsEq Type (Maybe Bool) (Maybe Bool)
typeSame = MkObsEq (MkObsEq ())

typeArrowSame :: ObsEq Type (Bool %U -> Nat) (Bool %U -> Nat)
typeArrowSame = MkObsEq (MkObsEq (), MkObsEq ())

typeDiffVoid :: ObsEq Type Bool Ordering -> Void
typeDiffVoid (MkObsEq v) = v

coeMaybeNothing ::
    forall (a :: Type) (b :: Type) (p :: ObsEq Type (Maybe a) (Maybe b)).
    Coe (Maybe a) (Maybe b) p 'Nothing :~: 'Nothing
coeMaybeNothing = Refl

coeListNil ::
    forall (a :: Type) (b :: Type) (p :: ObsEq Type [a] [b]).
    Coe [a] [b] p '[] :~: '[]
coeListNil = Refl

flipUnflipEqId :: ObsEq (Color %U -> Color) (flipColor . unflipColor) id
flipUnflipEqId = funext go
  where
    go :: foreach (c :: Color) -> ObsEq Color ((flipColor . unflipColor) c) (id c)
    go R = MkObsEq ()
    go G = MkObsEq ()
    go B = MkObsEq ()

unflipFlipEqId :: ObsEq (Color %U -> Color) (unflipColor . flipColor) id
unflipFlipEqId = funext go
  where
    go :: foreach (c :: Color) -> ObsEq Color ((unflipColor . flipColor) c) (id c)
    go R = MkObsEq ()
    go G = MkObsEq ()
    go B = MkObsEq ()

colorFlipIso :: ObsIso Color Color
colorFlipIso = MkObsIso flipColor unflipColor flipUnflipEqId unflipFlipEqId

-- ---------------------------------------------------------------------------
-- 4. Totality-gated transport (substObs, castObs, bare), coe, and UIP
-- ---------------------------------------------------------------------------

transportSubst :: Prop (not . not) -> Prop id
transportSubst px = withObsEq notNotEqId (substObs @(Bool %U -> Bool) @Prop @(not . not) @id px)

transportBare :: Prop (not . not) -> Prop id
transportBare px = withObsEq notNotEqId px

transportSymCast :: Prop id -> Prop (not . not)
transportSymCast px = withObsEq notNotEqId (castObs @(Bool %U -> Bool) @Prop @id @(not . not) px)

transportListRev :: ListProp (reverse . reverse) -> ListProp id
transportListRev px =
    withObsEq
        (revRevEqId @Bool)
        (substObs @([Bool] %U -> [Bool]) @ListProp @(reverse . reverse) @id px)

coeGivenType :: forall a b. ObsEq Type a b -> a -> b
coeGivenType eq x = withObsEq eq (coe eq x)

uipBoolTrue ::
    ('MkObsEq '() :: ObsEq Bool 'True 'True)
        :~: ('MkObsEq '() :: ObsEq Bool 'True 'True)
uipBoolTrue = obsUip @Bool @'True @'True @('MkObsEq '()) @('MkObsEq '())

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
    -- 1. Bool funext + ObsIso + HasObsEq
    () <- case happly notNotEqId True of MkObsEq () -> pure ()
    () <- case happly notNotEqId False of MkObsEq () -> pure ()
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

    -- 3. Automatic user-ADT, ObsEq Type, and Coe reduction via typeEvalPlugin
    () <- case colorSame of MkObsEq () -> pure ()
    () <- case boxSame of MkObsEq (MkObsEq (), MkObsEq ()) -> pure ()
    () <- case taggedSame of MkObsEq (MkObsEq (MkObsEq ())) -> pure ()
    () <- case typeSame of MkObsEq (MkObsEq ()) -> pure ()
    () <- case typeArrowSame of MkObsEq (MkObsEq (), MkObsEq ()) -> pure ()
    () <- case clientColorBoxEq of MkObsEq (MkObsEq (), MkObsEq ()) -> pure ()
    () <- case clientCoeRegularity @Bool @('MkObsEq '()) @'True of Refl -> pure ()
    () <- case clientCoePair @Bool @Nat @Bool @Nat @('MkObsEq '( 'MkObsEq '(), 'MkObsEq '())) @'True @'Zero of Refl -> pure ()
    () <- case clientCoeMaybeJust @Bool @Bool @('MkObsEq ('MkObsEq '())) @'True of Refl -> pure ()
    () <- case clientCoeListCons @Bool @Bool @('MkObsEq ('MkObsEq '())) @'True @'[] of Refl -> pure ()
    () <- case coeMaybeNothing @Bool @Bool @('MkObsEq ('MkObsEq '())) of Refl -> pure ()
    () <- case coeListNil @Bool @Bool @('MkObsEq ('MkObsEq '())) of Refl -> pure ()
    () <- case clientCohRefl @Bool @('MkObsEq '()) True of MkObsEq () -> pure ()
    assert "clientTermCoe" (clientTermCoe True == True)
    let _checkVoid1 = colorDiffVoid
        _checkVoid2 = taggedDiffVoid
        _checkVoid3 = typeDiffVoid
    case colorFlipIso of
        MkObsIso f g _ _ ->
            assert "colorFlipIso round-trip" (f (g R) == R && f (g G) == G && f (g B) == B)

    -- 4. Totality-gated transport, coe, and UIP
    assert "transportSubst preserves payload" (unProp (transportSubst (MkProp 42)) == 42)
    assert "transportBare preserves payload" (unProp (transportBare (MkProp 77)) == 77)
    assert "transportSymCast preserves payload" (unProp (transportSymCast (MkProp 99)) == 99)
    assert "transportListRev preserves payload" (unListProp (transportListRev (MkListProp 123)) == 123)
    assert "coeGivenType Bool" (coeGivenType (MkObsEq () :: ObsEq Type Bool Bool) False == False)
    () <- case uipBoolTrue of Refl -> pure ()

    -- 5. Negative controls (all 7 deferred type errors must fire)
    assertDeferredTypeError "badBoolEq" badBoolEq
    assertDeferredTypeError "badNotEqId" (happly badNotEqId True)
    assertDeferredTypeError "badColorNeq" badColorNeq
    assertDeferredTypeError "badTypeNeq" badTypeNeq
    assertDeferredTypeError "badCoeTarget" (badCoeTarget @('MkObsEq '()))
    assertDeferredTypeError "badTransportWithoutGiven" (badTransportWithoutGiven (MkProp 1))
    assertDeferredTypeError "badStrictTotalUnchecked" (badStrictTotalUnchecked (MkProp 1))

    putStrLn "dependent-ott-test: ALL PASSED (18 positive + 7 negative controls)"
