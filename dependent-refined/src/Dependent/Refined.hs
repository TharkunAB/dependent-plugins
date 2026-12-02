{-# LANGUAGE ExplicitNamespaces #-}

{- |
Module      : Dependent.Refined
Description : Native Liquid Types for Dependent Haskell
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Native refinement types built on Dependent Haskell (@-XDependentTypes@),
GHC @SourceTable@ and @TotalityInfo@ metadata, and direct Z3 SMT / Spacer
solving via "Dependent.Plugin.Refined".
-}
module Dependent.Refined (
    -- * First-class refinement subset type
    Refined (..),
    type (:|),

    -- * Constraint-style preconditions and verification classes
    Valid (..),
    SmtEq (..),
    LiquidChc,

    -- * Type-level predicate algebra
    And,
    Or,
    Not,
    Imp,
    Sub,

    -- * Refinement combinators
    refine,
    unrefine,
    weaken,
    withRefined,
    withVal,
    decide,
    bySmt,
    bySmtEq,
    refineChc,

    -- * Promoted mathematical Integer operators (SMT Int / LIA)
    (.>),
    (.>=),
    (.<),
    (.<=),
    (.==),
    (./=),
    (.+),
    (.-),
    (.*),
    negI,
    absI,

    -- * Promoted fixed-width 64-bit Int operators (SMT BitVec 64)
    gtInt,
    geInt,
    ltInt,
    leInt,
    eqInt,
    neInt,
    addInt,
    subInt,
    mulInt,

    -- * Promoted Natural operators (SMT Int >= 0)
    gtNat,
    geNat,
    ltNat,
    leNat,
    eqNat,
    neNat,
    addNat,
    mulNat,

    -- * Promoted Boolean operators
    notB,
    andB,
    orB,
) where

import Dependent.Refined.Primitives
