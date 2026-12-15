{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}
{-# OPTIONS_GHC -fplugin-opt=Dependent.Plugin.ObsEq:gpu-batch,gpu-probes=16384,timeout-us=100000 #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.ObsEq #-}

module GpuBatchPluginTests (
    gpuAccPlusLaw,
    gpuWord32XorLaw,
    gpuWord32CommLaw,
    gpuFallbackRBTree,
    gpuFallbackUnfoldLazy,
    badGpuSubtleWord32,
    badGpuSubtleInt,
    badGpuFallbackAccPartial,
    badGpuFallbackLoop,
) where

import Data.Type.Equality ((:~:) (Refl))
import Data.Word (Word32)
import Defs (
    Nat (..),
    RBTree (..),
    accPlus,
    insertRB,
    isValidBST,
    loopNat,
    plus,
    rbDomain,
    subtleBugInt,
    subtleBugWord32,
    toListRB,
    unfoldPlus,
    word32AddComm,
    word32XorSelf,
    zeroWord32,
 )
import Dependent.ObsEq (
    ObsEquivOn,
    checkObsEq,
    checkObsEqOn,
    defaultObsConfig,
    forType,
    obsEq,
    setTests,
    setTimeoutUs,
    totalObsConfig,
 )

-- 1. Positive total goals discharged by GPU/AVX-512 batch (Nat and Word32):
gpuAccPlusLaw :: foreach (m :: Nat) (n :: Nat) -> accPlus m n :~: plus m n
gpuAccPlusLaw _m _n = checkObsEq totalObsConfig

gpuWord32XorLaw :: foreach (x :: Word32) -> word32XorSelf x :~: zeroWord32
gpuWord32XorLaw _x = checkObsEq totalObsConfig

gpuWord32CommLaw :: foreach (x :: Word32) (y :: Word32) -> word32AddComm x y :~: word32AddComm y x
gpuWord32CommLaw _x _y = checkObsEq totalObsConfig

-- 2. Subtle large-input counterexample (fails ONLY at x == 12345) refuted by
-- 16,384-probe GPU/AVX-512 batch where default small sampling (max-size=20)
-- would never hit 12345!
badGpuSubtleWord32Proof :: foreach (x :: Word32) -> subtleBugWord32 x :~: x
badGpuSubtleWord32Proof _x = checkObsEq totalObsConfig

badGpuSubtleWord32 :: Word32 -> ()
badGpuSubtleWord32 x = case badGpuSubtleWord32Proof x of Refl -> ()

-- 3. Subtle large-input signed Int counterexample (fails ONLY at n == 5000):
badGpuSubtleIntProof :: foreach (n :: Int) -> subtleBugInt n :~: n
badGpuSubtleIntProof _n = checkObsEq totalObsConfig

badGpuSubtleInt :: Int -> ()
badGpuSubtleInt n = case badGpuSubtleIntProof n of Refl -> ()

-- 4. Fallback tests: unsupported datatypes, partial demand probes, and loops
-- must fall back cleanly to the bytecode Kleene evaluator!
gpuFallbackRBTree ::
    foreach (x :: Nat) (y :: Nat) (t :: RBTree Nat) ->
    (isValidBST t ~ True) =>
    ObsEquivOn toListRB (insertRB x (insertRB y t)) (insertRB y (insertRB x t))
gpuFallbackRBTree _x _y _t = checkObsEqOn (forType rbDomain (setTests 40 totalObsConfig)) toListRB

gpuFallbackUnfoldLazy :: foreach (m :: Nat) (n :: Nat) -> unfoldPlus m n :~: plus m n
gpuFallbackUnfoldLazy _m _n = obsEq

-- accPlus passes all 16,384 total probes on GPU, but default obsEq sets
-- partial-pct=25, so it must fall back to Kleene partiality testing and refute!
badGpuFallbackAccPartialProof :: foreach (m :: Nat) (n :: Nat) -> accPlus m n :~: plus m n
badGpuFallbackAccPartialProof _m _n = obsEq

badGpuFallbackAccPartial :: accPlus Zero Zero :~: plus Zero Zero
badGpuFallbackAccPartial = badGpuFallbackAccPartialProof Zero Zero

-- Non-terminating loop hits GPU superstep cutoff -> falls back to bytecode -> Inconclusive!
badGpuFallbackLoopProof :: foreach (n :: Nat) -> loopNat n :~: loopNat (Succ n)
badGpuFallbackLoopProof _n = checkObsEq (setTests 3 (setTimeoutUs 1500 defaultObsConfig))

badGpuFallbackLoop :: ()
badGpuFallbackLoop = case badGpuFallbackLoopProof Zero of Refl -> ()
