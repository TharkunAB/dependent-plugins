{- |
Module      : Dependent.Plugin.Refined
Description : Native Liquid Types plugin for Dependent Haskell
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Four-layer native Liquid Types plugin built directly on Dependent Haskell:

1. Layer 1 ("Dependent.Refined"): @Refined@ / @(:|)@, @Valid@, @SmtEq@,
   @LiquidChc@, and promoted arithmetic operators.
2. Layer 2 (@typeEvalPlugin@): pure syntactic reduction for Boolean and
   refinement predicate algebra (@And@, @Or@, @Not@, @Imp@, @Sub@).
3. Layer 3 (@tcPlugin@): Z3 SMT discharge of @Valid@, @SmtEq@, and
   @Valid (Sub a p q)@ with zero-reflect @SourceTable@ / Core-unfolding PLE
   and totality gating.
4. Layer 4 (read-only @installCoreToDos@): Core Horn pass translating
   unannotated local recursive loops into @liquid-fixpoint@ NNF Horn queries
   solved by @Language.Fixpoint.Horn.Solve@ before code generation.

Standalone termination-measure and refinement-totality analysis is exposed in
"Dependent.Plugin.Refined.Totality", ready to wire onto GHC's
@totalityCheckPlugin@ hook.

Enable with:

@
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined #-}
@

Supported @-fplugin-opt=Dependent.Plugin.Refined:...@ options:

* @moral@ (default): reject @VerdictNotTotal@; accept @VerdictTotal@ and
  @TotalityUnchecked@.
* @strict-total@: require @VerdictTotal@ on all imported functions.
* @allow-assuming@: allow @VerdictTotalAssuming@ under @strict-total@.
* @bv64@ (default): model fixed-width Haskell 'Int' as @(_ BitVec 64)@.
* @int-unbounded@: model Haskell 'Int' as unbounded SMT @Int@ (opt-in).
* @ple-depth=N@ (default 3): bounded PLE unfolding fuel.
* @timeout=N@ (default 5): per-query Z3 timeout in seconds.
* @z3=PATH@: explicit path to the Z3 executable.
* @trace@: print SMT/CHC queries and Spacer-inferred invariants to @stderr@.
-}
module Dependent.Plugin.Refined (
    plugin,
    TotalityPolicy (..),
    IntMode (..),
    RefinedPluginOpts (..),
    defaultRefinedPluginOpts,
    parseRefinedPluginOpts,
) where

import Dependent.Plugin.Refined.CoreChc (runCoreChcPass)
import Dependent.Plugin.Refined.Smt (
    IntMode (..),
    RefinedPluginOpts (..),
    TotalityPolicy (..),
    defaultRefinedPluginOpts,
    parseRefinedPluginOpts,
 )
import Dependent.Plugin.Refined.TcPlugin (refinedTcPlugin)
import Dependent.Plugin.Refined.TypeEval (refinedTypeEvalPlugin)

import GHC.Plugins hiding (TcPlugin, (<>))

-- | GHC plugin entry point wiring all four refinement verification layers.
plugin :: Plugin
plugin =
    defaultPlugin
        { typeEvalPlugin = \rawOpts ->
            case parseRefinedPluginOpts rawOpts of
                Right opts -> Just (refinedTypeEvalPlugin opts)
                Left _ -> Nothing
        , tcPlugin = \rawOpts ->
            case parseRefinedPluginOpts rawOpts of
                Right opts -> Just (refinedTcPlugin opts)
                Left _ -> Nothing
        , installCoreToDos = \rawOpts todos ->
            case parseRefinedPluginOpts rawOpts of
                Left err ->
                    liftIO (throwGhcExceptionIO (ProgramError ("Dependent.Plugin.Refined: " ++ err)))
                Right opts ->
                    pure (CoreDoPluginPass "Dependent.Refined.CoreChc" (runCoreChcPass opts) : todos)
        , pluginRecompile = flagRecompile
        }
