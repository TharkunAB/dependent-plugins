{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
{-# OPTIONS_GHC -dcore-lint -fplugin=Dependent.Plugin.EqSat -fplugin-opt=Dependent.Plugin.EqSat:strict-fc,trace #-}

-- | 100% UnivCo-free Core proof synthesis tests!
-- Compiled with BOTH @strict-fc@ (forbids UnivCo!) AND @-dcore-lint@ (GHC Core
-- verifier checks every synthesized Core expression, Refl case match, and
-- System FC coercion!).
module ZeroUnivCoTests (
    zeroUnivReassoc,
    zeroUnivReassocVec,
    zeroUnivAppendAssoc,
    zeroUnivLengthAppendAC,
    zeroUnivGivenPlusLaw,
) where

import Data.Type.Equality ((:~:) (Refl))
import Defs (
    Nat (..),
    Vec (..),
    append (..),
    lawAppendAssoc,
    lawAppendNilR,
    lawLengthAppend,
    lawPlusAssoc,
    lawPlusComm,
    lawPlusSuccR,
    lawPlusZeroR,
    listLen (..),
    plus (..),
 )
import Dependent.EqSat (castEqSat, eqSat)

-- | AC rearrangement over Peano addition — compiled to nested Case Refl over
-- lawPlusAssoc and lawPlusComm with ZERO UnivCo!
zeroUnivReassoc ::
    foreach (n :: Nat) (m :: Nat) (k :: Nat) ->
    plus n (plus m k) :~: plus (plus k n) m
zeroUnivReassoc _ _ _ = eqSat

-- | Length-indexed Vec transport with ZERO UnivCo (verified by -dcore-lint!).
zeroUnivReassocVec ::
    foreach (n :: Nat) (m :: Nat) (k :: Nat) ->
    Vec a (plus n (plus m k)) ->
    Vec a (plus (plus k n) m)
zeroUnivReassocVec _ _ _ = castEqSat

-- | Polymorphic list append associativity with ZERO UnivCo!
zeroUnivAppendAssoc ::
    foreach (xs :: [Nat]) (ys :: [Nat]) (zs :: [Nat]) ->
    append xs (append ys zs) :~: append (append xs ys) zs
zeroUnivAppendAssoc _ _ _ = eqSat

-- | 6-step multi-theory Vec transport (lengthAppend + appendAssoc + plusComm)
-- compiled to a 100% UnivCo-free Core proof term!
zeroUnivLengthAppendAC ::
    foreach (xs :: [Nat]) (ys :: [Nat]) (zs :: [Nat]) ->
    Vec a (listLen (append xs (append ys zs))) ->
    Vec a (plus (listLen zs) (plus (listLen xs) (listLen ys)))
zeroUnivLengthAppendAC _ _ _ = castEqSat

-- | Combining in-scope Given equality + SourceTable axiom + EqSatLaw plusComm
-- into a single zero-UnivCo Core proof term!
zeroUnivGivenPlusLaw ::
    foreach (n :: Nat) (m :: Nat) (k :: Nat) ->
    (plus n m ~ k) =>
    plus (Succ m) n :~: Succ k
zeroUnivGivenPlusLaw _ _ _ = eqSat
