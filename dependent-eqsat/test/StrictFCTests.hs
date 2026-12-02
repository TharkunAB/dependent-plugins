{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -dcore-lint -fplugin=Dependent.Plugin.EqSat -fplugin-opt=Dependent.Plugin.EqSat:strict-fc,trace #-}

-- | Tests compiled under @strict-fc@ mode with @-dcore-lint@: EVERY solved
-- constraint in this module is discharged by a 100% pure System FC 'CoercionN'
-- with ZERO 'UnivCo's!
module StrictFCTests (
    fcCongClosureClassic,
    fcCongClosurePlus,
    fcVecCongClosure,
) where

import Data.Type.Equality ((:~:) (Refl))
import Defs (Nat (..), Vec (..), plus (..))

-- | Classic Nieuwenhuis-Oliveras (2005) congruence closure benchmark:
-- @[G] f (f (f x)) ~ x, [G] f (f x) ~ x => [W] f x ~ x@.
-- GHC's built-in solver cannot discharge this; EqSat proves it constructively
-- in pure System FC with zero 'UnivCo's!
fcCongClosureClassic ::
    foreach (f :: Nat -> Nat) (x :: Nat) ->
    (f (f (f x)) ~ x, f (f x) ~ x) =>
    f x :~: x
fcCongClosureClassic _ _ = Refl

-- | Congruence closure combined with SourceTable closed type-family reduction:
-- @[G] f (f (f m)) ~ m, [G] f (f m) ~ m => [W] plus (Succ (f m)) n ~ Succ (plus m n)@.
fcCongClosurePlus ::
    foreach (f :: Nat -> Nat) (m :: Nat) (n :: Nat) ->
    (f (f (f m)) ~ m, f (f m) ~ m) =>
    plus (Succ (f m)) n :~: Succ (plus m n)
fcCongClosurePlus _ _ _ = Refl

-- | Vector transport backed by pure System FC congruence closure (zero UnivCo).
fcVecCongClosure ::
    foreach (f :: Nat -> Nat) (n :: Nat) ->
    (f (f (f n)) ~ n, f (f n) ~ n) =>
    Vec a (f n) ->
    Vec a n
fcVecCongClosure _ _ v = v
