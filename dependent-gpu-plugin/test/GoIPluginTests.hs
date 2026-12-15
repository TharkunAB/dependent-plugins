{-# LANGUAGE LogicalTypes #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.GoI -fplugin-opt=Dependent.Plugin.GoI:superopt #-}

{- |
Module      : GoIPluginTests
Description : Ordinary Dependent Haskell functions (incl. %L) compiled by Dependent.Plugin.GoI
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

End-to-end test module compiled with @-fplugin=Dependent.Plugin.GoI@.
Functions below are written in plain Dependent Haskell (both general pure
numeric/ADT functions and System DE closed-structural @%L@ functions) with
zero HOAS combinators; the Core plugin validates and compiles each call site
at compile time into a static precompiled GoI/INet program.
-}
module GoIPluginTests (
    runPluginParitySuite,
) where

import Data.Bits (xor)
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)
import Dependent.GoI (
    GoIBackend (..),
    GoIConfig (..),
    GoIEngine (..),
    GoIMode (..),
    GoITree (..),
    defaultGoIConfig,
    runViaGoIBatchWith,
    runViaGoILBoolBatchWith,
    runViaGoILNatWith,
    runViaGoIWith,
 )
import GHC.TerminationMode (L)
import System.Exit (exitFailure)

--------------------------------------------------------------------------------
-- Ordinary Dependent Haskell Functions Offloaded at Compile Time
--------------------------------------------------------------------------------

polyFn :: Word32 -> Word32
polyFn x =
    let y = x * 3 + 5
     in (y * y) `xor` x

signedIntFn :: Int -> Int
signedIntFn x = x * (-3) + 10

-- | Five-tuple cyclic rotation used to test optimal Lafont DUP sharing.
rot5Fn ::
    (Word32, (Word32, (Word32, (Word32, Word32)))) ->
    (Word32, (Word32, (Word32, (Word32, Word32))))
rot5Fn t =
    case t of
        (a, r1) ->
            case r1 of
                (b, r2) ->
                    case r2 of
                        (c, r3) ->
                            case r3 of
                                (d, e) -> (b, (c, (d, (e, a))))

-- | Plain Haskell 16-level let-shared composition: 2^16 = 65,536 rotations in O(16) DUP steps!
churchExp16Fn :: Word32 -> Word32
churchExp16Fn s =
    let f0 = rot5Fn
        f1 x = f0 (f0 x)
        f2 x = f1 (f1 x)
        f3 x = f2 (f2 x)
        f4 x = f3 (f3 x)
        f5 x = f4 (f4 x)
        f6 x = f5 (f5 x)
        f7 x = f6 (f6 x)
        f8 x = f7 (f7 x)
        f9 x = f8 (f8 x)
        f10 x = f9 (f9 x)
        f11 x = f10 (f10 x)
        f12 x = f11 (f11 x)
        f13 x = f12 (f12 x)
        f14 x = f13 (f13 x)
        f15 x = f14 (f14 x)
        f16 x = f15 (f15 x)
        inp = (s, (s + 1, (s + 2, (s + 3, s + 4))))
     in case f16 inp of
            (x0, _) -> x0

-- | Ordinary recursive Fibonacci function.
fibFn :: Word32 -> Word32
fibFn n =
    if n < 2
        then n
        else fibFn (n - 1) + fibFn (n - 2)

-- | Ordinary recursive binary tree fold over GoITree Word32.
treeSumFn :: GoITree Word32 -> Word32
treeSumFn tr = case tr of
    GLeaf x -> x * 2
    GNode l r -> treeSumFn l + treeSumFn r

-- | Genuine System DE logical %L Boolean function (Primops INet, Pure 0-ALU INet, and DeltaVM).
notAndL :: Bool %L -> Bool
notAndL b = case b of
    True -> False
    False -> True

-- | Pure Peano Nat addition used inside a genuine System DE logical %L Nat function.
addNat :: Nat -> Nat -> Nat
addNat Zero y = y
addNat (Succ k) y = Succ (addNat k y)

add3NatL :: Nat %L -> Nat
add3NatL n = addNat n (Succ (Succ (Succ Zero)))

--------------------------------------------------------------------------------
-- End-to-End Parity Verification Against Direct GHC Execution
--------------------------------------------------------------------------------

assertEq :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEq msg got expected
    | got == expected = putStrLn ("  PASS: " ++ msg)
    | otherwise = do
        putStrLn ("  FAIL: " ++ msg ++ " (got=" ++ show got ++ ", expected=" ++ show expected ++ ")")
        exitFailure

runPluginParitySuite :: String -> GoIBackend -> IO ()
runPluginParitySuite label bk = do
    let cfgPrim = defaultGoIConfig{goiBackend = bk, goiEngine = INet, goiMode = Primops, goiSuperopt = True}
        cfgPure = defaultGoIConfig{goiBackend = bk, goiEngine = INet, goiMode = Pure, goiSuperopt = True}
        cfgDvm = defaultGoIConfig{goiBackend = bk, goiEngine = DeltaVM, goiMode = Pure, goiSuperopt = True, goiDeltaCap = 24, goiDeltaTicks = 512}

    let wInputs = [0, 1, 7, 42, 1000 :: Word32]
    ysW <- runViaGoIBatchWith cfgPrim polyFn wInputs
    assertEq (label ++ " plugin polyFn (Word32 -> Word32)") ysW (map polyFn wInputs)

    let iInputs = [-5, 0, 4, 10 :: Int]
    ysI <- runViaGoIBatchWith cfgPrim signedIntFn iInputs
    assertEq (label ++ " plugin signedIntFn (Int -> Int)") ysI (map signedIntFn iInputs)

    let cInputs = [100, 200, 300 :: Word32]
    ysC <- runViaGoIBatchWith cfgPrim churchExp16Fn cInputs
    -- 2^16 mod 5 == 1, so each 5-tuple rotates left by 1 -> s + 1
    assertEq (label ++ " plugin optimal-sharing churchExp16Fn (2^16 rot5 in O(16))") ysC [101, 201, 301]

    let fInputs = [0, 1, 5, 7, 10 :: Word32]
    ysF <- runViaGoIBatchWith cfgPrim fibFn fInputs
    assertEq (label ++ " plugin recursive fibFn") ysF (map fibFn fInputs)

    let tr = GNode (GNode (GLeaf 3) (GLeaf 5)) (GLeaf 7)
    trGot <- runViaGoIWith cfgPrim treeSumFn tr
    assertEq (label ++ " plugin recursive GoITree treeSumFn") trGot (treeSumFn tr)

    -- Genuine System DE %L functions across Primops INet, Pure 0-ALU INet, and Certified DeltaVM!
    bPrim <- runViaGoILBoolBatchWith cfgPrim notAndL [True, False]
    assertEq (label ++ " plugin %L Primops Bool notAndL") bPrim [False, True]
    bPure <- runViaGoILBoolBatchWith cfgPure notAndL [True, False]
    assertEq (label ++ " plugin %L Pure 0-ALU INet Bool notAndL") bPure [False, True]
    bDvm <- runViaGoILBoolBatchWith cfgDvm notAndL [True, False]
    assertEq (label ++ " plugin %L DeltaVM Bool notAndL") bDvm [False, True]

    let n2 = Succ (Succ Zero)
        n5 = Succ (Succ (Succ (Succ (Succ Zero))))
    nPure <- runViaGoILNatWith cfgPure add3NatL n2
    assertEq (label ++ " plugin %L Pure 0-ALU INet Nat add3NatL") nPure n5
    nDvm <- runViaGoILNatWith cfgDvm add3NatL n2
    assertEq (label ++ " plugin %L DeltaVM Nat add3NatL") nDvm n5
