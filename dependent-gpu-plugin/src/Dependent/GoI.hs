{-# LANGUAGE LogicalTypes #-}
{-# LANGUAGE MagicHash #-}

{- |
Module      : Dependent.GoI
Description : Compile-time GPU GoI offload entry points (polymorphic and logical %L)
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

User-facing entry points for offloading ordinary Dependent Haskell functions
to Geometry of Interaction and Lafont Interaction Net backends via the
"Dependent.Plugin.GoI" GHC Core plugin.

Provides both polymorphic entry points ('runViaGoI', 'runViaGoIBatch',
'runViaGoIWith', 'runViaGoIBatchWith') and closed-structural Dependent Haskell
logical-arrow @%L@ entry points ('runViaGoILBool', 'runViaGoILBoolWith',
'runViaGoILBoolBatchWith', 'runViaGoILNat', 'runViaGoILNatWith',
'runViaGoILNatBatchWith').

Enable the plugin in calling modules with:

@
{-# LANGUAGE LogicalTypes #-}
{-# LANGUAGE MagicHash #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.GoI #-}
@
-}
module Dependent.GoI (
    -- * Configuration and marshaling re-exports
    GoIBackend (..),
    GoIEngine (..),
    GoIMode (..),
    GoIConfig (..),
    defaultGoIConfig,
    GoITree (..),
    GoICodec (..),

    -- * Polymorphic offload entry points (rewritten at compile time by Dependent.Plugin.GoI)
    runViaGoI,
    runViaGoIBatch,
    runViaGoIWith,
    runViaGoIBatchWith,

    -- * Closed-structural logical %L entry points (enforced by GHC LogicalTypes + plugin)
    runViaGoILBool,
    runViaGoILBoolWith,
    runViaGoILBoolBatchWith,
    runViaGoILNat,
    runViaGoILNatWith,
    runViaGoILNatBatchWith,

    -- * Precompiled runtime dispatch targets (spliced by Dependent.Plugin.GoI)
    unpackGoIProg,
    defaultPluginGoIConfig,
    runCompiledGoI,
    runCompiledGoIBatch,
    runCompiledGoIBool,
    runCompiledGoIBoolBatch,
    runCompiledGoINat,
    runCompiledGoINatBatch,
) where

import Data.GPU.GoI (
    GoIBackend (..),
    GoICodec (..),
    GoIConfig (..),
    GoIEngine (..),
    GoIMode (..),
    GoITree (..),
    defaultGoIConfig,
    runSerializedFProgBatchWith,
    runSerializedFProgWith,
 )
import Data.Nat.Dependent (Nat)
import GHC.Exts (Addr#, unpackCStringUtf8#)
import GHC.TerminationMode (L)

{- | Execute a validated pure Haskell function @a -> b@ on a single input using
'defaultGoIConfig'. Rewritten at compile time by "Dependent.Plugin.GoI".
-}
{-# NOINLINE runViaGoI #-}
runViaGoI :: (GoICodec a, GoICodec b) => (a -> b) -> a -> IO b
runViaGoI _ _ =
    error "Dependent.GoI.runViaGoI requires -fplugin=Dependent.Plugin.GoI (no silent runtime fallback)"

{- | Execute a validated pure Haskell function @a -> b@ across a batch of inputs
in parallel using 'defaultGoIConfig'. Rewritten at compile time by "Dependent.Plugin.GoI".
-}
{-# NOINLINE runViaGoIBatch #-}
runViaGoIBatch :: (GoICodec a, GoICodec b) => (a -> b) -> [a] -> IO [b]
runViaGoIBatch _ _ =
    error "Dependent.GoI.runViaGoIBatch requires -fplugin=Dependent.Plugin.GoI (no silent runtime fallback)"

{- | Execute a validated pure Haskell function @a -> b@ on a single input with
an explicit 'GoIConfig'. Rewritten at compile time by "Dependent.Plugin.GoI".
-}
{-# NOINLINE runViaGoIWith #-}
runViaGoIWith :: (GoICodec a, GoICodec b) => GoIConfig -> (a -> b) -> a -> IO b
runViaGoIWith _ _ _ =
    error "Dependent.GoI.runViaGoIWith requires -fplugin=Dependent.Plugin.GoI (no silent runtime fallback)"

{- | Execute a validated pure Haskell function @a -> b@ across a batch of inputs
in parallel with an explicit 'GoIConfig'. Rewritten at compile time by "Dependent.Plugin.GoI".
-}
{-# NOINLINE runViaGoIBatchWith #-}
runViaGoIBatchWith :: (GoICodec a, GoICodec b) => GoIConfig -> (a -> b) -> [a] -> IO [b]
runViaGoIBatchWith _ _ _ =
    error "Dependent.GoI.runViaGoIBatchWith requires -fplugin=Dependent.Plugin.GoI (no silent runtime fallback)"

-- | Execute a logical-mode @Bool %L -> Bool@ function using 'defaultGoIConfig'.
{-# NOINLINE runViaGoILBool #-}
runViaGoILBool :: (Bool %L -> Bool) -> Bool -> IO Bool
runViaGoILBool _ _ =
    error "Dependent.GoI.runViaGoILBool requires -fplugin=Dependent.Plugin.GoI"

-- | Execute a logical-mode @Bool %L -> Bool@ function with an explicit 'GoIConfig'.
{-# NOINLINE runViaGoILBoolWith #-}
runViaGoILBoolWith :: GoIConfig -> (Bool %L -> Bool) -> Bool -> IO Bool
runViaGoILBoolWith _ _ _ =
    error "Dependent.GoI.runViaGoILBoolWith requires -fplugin=Dependent.Plugin.GoI"

-- | Execute a logical-mode @Bool %L -> Bool@ function over a batch with an explicit 'GoIConfig'.
{-# NOINLINE runViaGoILBoolBatchWith #-}
runViaGoILBoolBatchWith :: GoIConfig -> (Bool %L -> Bool) -> [Bool] -> IO [Bool]
runViaGoILBoolBatchWith _ _ _ =
    error "Dependent.GoI.runViaGoILBoolBatchWith requires -fplugin=Dependent.Plugin.GoI"

-- | Execute a logical-mode @Nat %L -> Nat@ function using 'defaultGoIConfig'.
{-# NOINLINE runViaGoILNat #-}
runViaGoILNat :: (Nat %L -> Nat) -> Nat -> IO Nat
runViaGoILNat _ _ =
    error "Dependent.GoI.runViaGoILNat requires -fplugin=Dependent.Plugin.GoI"

-- | Execute a logical-mode @Nat %L -> Nat@ function with an explicit 'GoIConfig'.
{-# NOINLINE runViaGoILNatWith #-}
runViaGoILNatWith :: GoIConfig -> (Nat %L -> Nat) -> Nat -> IO Nat
runViaGoILNatWith _ _ _ =
    error "Dependent.GoI.runViaGoILNatWith requires -fplugin=Dependent.Plugin.GoI"

-- | Execute a logical-mode @Nat %L -> Nat@ function over a batch with an explicit 'GoIConfig'.
{-# NOINLINE runViaGoILNatBatchWith #-}
runViaGoILNatBatchWith :: GoIConfig -> (Nat %L -> Nat) -> [Nat] -> IO [Nat]
runViaGoILNatBatchWith _ _ _ =
    error "Dependent.GoI.runViaGoILNatBatchWith requires -fplugin=Dependent.Plugin.GoI"

-- | Default configuration defined in "Dependent.GoI" for plugin-spliced calls.
{-# NOINLINE defaultPluginGoIConfig #-}
defaultPluginGoIConfig :: GoIConfig
defaultPluginGoIConfig = defaultGoIConfig

-- | Unpack a static UTF-8 C-string payload spliced by "Dependent.Plugin.GoI".
{-# NOINLINE unpackGoIProg #-}
unpackGoIProg :: Addr# -> String
unpackGoIProg = unpackCStringUtf8#

{- | Runtime dispatch target spliced by "Dependent.Plugin.GoI" for single-input
calls. Executes a compile-time validated and serialized 'Data.GPU.INet.Compile.FProg'.
-}
{-# NOINLINE runCompiledGoI #-}
runCompiledGoI :: (GoICodec a, GoICodec b) => GoIConfig -> String -> a -> IO b
runCompiledGoI = runSerializedFProgWith

{- | Runtime dispatch target spliced by "Dependent.Plugin.GoI" for batch calls.
Executes a compile-time validated and serialized 'Data.GPU.INet.Compile.FProg'.
-}
{-# NOINLINE runCompiledGoIBatch #-}
runCompiledGoIBatch :: (GoICodec a, GoICodec b) => GoIConfig -> String -> [a] -> IO [b]
runCompiledGoIBatch = runSerializedFProgBatchWith

-- | Monomorphic runtime dispatch target for @Bool %L -> Bool@ calls.
{-# NOINLINE runCompiledGoIBool #-}
runCompiledGoIBool :: GoIConfig -> String -> Bool -> IO Bool
runCompiledGoIBool = runSerializedFProgWith

-- | Monomorphic runtime dispatch target for @Bool %L -> Bool@ batch calls.
{-# NOINLINE runCompiledGoIBoolBatch #-}
runCompiledGoIBoolBatch :: GoIConfig -> String -> [Bool] -> IO [Bool]
runCompiledGoIBoolBatch = runSerializedFProgBatchWith

-- | Monomorphic runtime dispatch target for @Nat %L -> Nat@ calls.
{-# NOINLINE runCompiledGoINat #-}
runCompiledGoINat :: GoIConfig -> String -> Nat -> IO Nat
runCompiledGoINat = runSerializedFProgWith

-- | Monomorphic runtime dispatch target for @Nat %L -> Nat@ batch calls.
{-# NOINLINE runCompiledGoINatBatch #-}
runCompiledGoINatBatch :: GoIConfig -> String -> [Nat] -> IO [Nat]
runCompiledGoINatBatch = runSerializedFProgBatchWith
