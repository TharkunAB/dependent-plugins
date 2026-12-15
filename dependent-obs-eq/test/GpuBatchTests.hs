{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}

module GpuBatchTests (
    runGpuBatchTests,
) where

import Control.Exception (TypeError (..), evaluate, try)
import Control.Monad (forM_)
import Data.GPU.INet.Compile (FExpr (..), FOp (..), FProg (..))
import Data.GPU.Runtime.Native (Backend (..), supportedBackends)
import Data.List (isInfixOf, isPrefixOf)
import Data.Type.Equality ((:~:) (Refl))
import Data.Word (Word32)
import Defs (
    Nat (..),
    RBTree (..),
    subtleBugInt,
    subtleBugWord32,
 )
import Dependent.ObsEq (
    GuardResult (..),
    ObsEquivOn (..),
    ObsGen (..),
    defaultObsConfig,
    evalObsSample,
    runObsSeededLoop,
    setTests,
    setTimeoutUs,
    totalObsConfig,
 )
import Dependent.Plugin.ObsEq (
    DischargePolicy (..),
    EvalBackend (..),
    PluginOpts (..),
    parsePluginOpts,
 )
import Dependent.Plugin.ObsEq.GpuBatch (
    GoIBackend (..),
    GpuBatchConfig (..),
    GpuBatchOutcome (..),
    GpuBatchStats (..),
    GpuProbeVal (..),
    GpuValKind (..),
    decodeProbeInputs,
    defaultGpuBatchConfig,
    mkEqualityCheckFExpr,
    runGpuEqualityBatch,
    sessionResolvedBackend,
    withGpuBatchSession,
 )
import GHC.Clock (getMonotonicTimeNSec)
import GpuBatchPluginTests (
    badGpuFallbackAccPartial,
    badGpuFallbackLoop,
    badGpuSubtleInt,
    badGpuSubtleWord32,
    gpuAccPlusLaw,
    gpuFallbackRBTree,
    gpuFallbackUnfoldLazy,
    gpuWord32CommLaw,
    gpuWord32XorLaw,
 )
import System.IO (BufferMode (LineBuffering), hSetBuffering, stdout)
import Text.Printf (printf)

assertGpu :: String -> Bool -> IO ()
assertGpu label ok
    | ok = pure ()
    | otherwise = error ("GPU batch assertion failed: " ++ label)

assertDeferred :: String -> a -> IO ()
assertDeferred label thunk = do
    res <- try @TypeError (evaluate thunk)
    case res of
        Left (TypeError msg) ->
            assertGpu (label ++ " non-empty message") (not (null msg))
        Right _ ->
            error ("Expected deferred TypeError for '" ++ label ++ "', but evaluation succeeded!")

-- ---------------------------------------------------------------------------
-- Hand-Built FProg Benchmarks & Parity Targets
-- ---------------------------------------------------------------------------

-- | Pure Scott Nat: accPlus m n == plus m n (linear in second arg, zero DUP).
accPlusVsPlusProg :: FProg
accPlusVsPlusProg =
    let scottSucc x = FLam "$nz" (FLam "$ns" (FApp (FVar "$ns") x))
        plusDef =
            ( "plus"
            , FLam "m" $
                FApp
                    (FApp (FVar "m") (FLam "n" (FVar "n")))
                    (FLam "k" (FLam "n" (scottSucc (FApp (FApp (FRef "plus") (FVar "k")) (FVar "n")))))
            )
        accDef =
            ( "accPlus"
            , FLam "m" $
                FApp
                    (FApp (FVar "m") (FLam "n" (FVar "n")))
                    (FLam "k" (FLam "n" (FApp (FApp (FRef "accPlus") (FVar "k")) (scottSucc (FVar "n")))))
            )
        lhs = FApp (FApp (FRef "accPlus") (FVar "x")) (FVar "y")
        rhs = FApp (FApp (FRef "plus") (FVar "x")) (FVar "y")
        (eqDefs, eqExpr) = mkEqualityCheckFExpr (GpuNat True) lhs rhs
     in FProg (plusDef : accDef : eqDefs) (FLam "x" (FLam "y" eqExpr))

-- | Pure Word32 identity: ((x * 3 + 5) `xor` (x * 3 + 5)) == 0.
word32XorIdentityProg :: FProg
word32XorIdentityProg =
    let y = FOp2 FAdd (FOp2 FMul (FVar "x") (FNum 3)) (FNum 5)
        lhs = FLet "y" y (FOp2 FXor (FVar "y") (FVar "y"))
        (eqDefs, eqExpr) = mkEqualityCheckFExpr GpuWord32 lhs (FNum 0)
     in FProg eqDefs (FLam "x" eqExpr)

-- | Subtle Word32 bug: agrees with id everywhere except x == 12345.
subtleBugWord32Prog :: FProg
subtleBugWord32Prog =
    let lhs = FIf (FOp2 FEq (FVar "x") (FNum 12345)) (FNum 0) (FVar "x")
        (eqDefs, eqExpr) = mkEqualityCheckFExpr GpuWord32 lhs (FVar "x")
     in FProg eqDefs (FLam "x" eqExpr)

-- | Subtle signed Int bug: agrees with id everywhere except n == 5000.
subtleBugIntProg :: FProg
subtleBugIntProg =
    let lhs = FIf (FOp2 FEq (FVar "n") (FNum 5000)) (FNum 0) (FVar "n")
        (eqDefs, eqExpr) = mkEqualityCheckFExpr GpuInt lhs (FVar "n")
     in FProg eqDefs (FLam "n" eqExpr)

-- | Subtle Nat pair bug: agrees with plus m n everywhere except (m == 37, n == 41).
subtleBugNatPairProg :: FProg
subtleBugNatPairProg =
    let scottSucc x = FLam "$nz" (FLam "$ns" (FApp (FVar "$ns") x))
        plusDef =
            ( "plus"
            , FLam "m" $
                FApp
                    (FApp (FVar "m") (FLam "n" (FVar "n")))
                    (FLam "k" (FLam "n" (scottSucc (FApp (FApp (FRef "plus") (FVar "k")) (FVar "n")))))
            )
        natToW32Def =
            ( "natToW"
            , FLam "n" $
                FApp
                    (FApp (FVar "n") (FNum 0))
                    (FLam "k" (FOp2 FAdd (FNum 1) (FApp (FRef "natToW") (FVar "k"))))
            )
        isBug =
            FOp2
                FAnd
                (FOp2 FEq (FApp (FRef "natToW") (FVar "m")) (FNum 37))
                (FOp2 FEq (FApp (FRef "natToW") (FVar "n")) (FNum 41))
        plusCall = FApp (FApp (FRef "plus") (FVar "m")) (FVar "n")
        scottZero = FLam "$nz" (FLam "$ns" (FVar "$nz"))
        lhs = FIf isBug scottZero plusCall
        (eqDefs, eqExpr) = mkEqualityCheckFExpr (GpuNat True) lhs plusCall
     in FProg (plusDef : natToW32Def : eqDefs) (FLam "m" (FLam "n" eqExpr))

-- | Non-terminating self-recursion used to verify clean Inconclusive fallback.
divergingLoopProg :: FProg
divergingLoopProg =
    let loopDef = ("spin", FLam "x" (FApp (FRef "spin") (FOp2 FAdd (FVar "x") (FNum 1))))
        (eqDefs, eqExpr) = mkEqualityCheckFExpr GpuWord32 (FApp (FRef "spin") (FVar "x")) (FVar "x")
     in FProg (loopDef : eqDefs) (FLam "x" eqExpr)

-- ---------------------------------------------------------------------------
-- Per-Backend Parity & Refutation Verification
-- ---------------------------------------------------------------------------

fmtStats :: GpuBatchStats -> String
fmtStats st =
    printf
        "[%s] probes=%d dev=%.3f ms e2e=%.3f ms steps=%d inters=%d"
        (show (gbsBackend st))
        (gbsProbes st)
        (gbsDeviceMs st)
        (gbsE2EMs st)
        (gbsSupersteps st)
        (gbsInteractions st)

runBackendSuite :: String -> GoIBackend -> IO ()
runBackendSuite label reqBk =
    withGpuBatchSession reqBk $ \sess -> do
        let actualBk = sessionResolvedBackend sess
            baseCfg = defaultGpuBatchConfig{gbcBackend = actualBk, gbcSuperopt = True}
        putStrLn ("--- GPU Batch Suite: " ++ label ++ " (resolved=" ++ show actualBk ++ ") ---")

        -- Warmup 1 tiny batch so CUDA/OpenMP thread pools are warm before timing
        _ <- runGpuEqualityBatch sess baseCfg{gbcProbes = 64} [GpuWord32] word32XorIdentityProg

        -- 1. Positive parity: accPlus m n == plus m n (4,096 probes + 16,384 probes!)
        outAcc4k <-
            runGpuEqualityBatch
                sess
                baseCfg{gbcProbes = 4096, gbcMaxSize = 20, gbcMaxSupersteps = 4096}
                [GpuNat True, GpuNat True]
                accPlusVsPlusProg
        case outAcc4k of
            GpuBatchPassed st ->
                putStrLn ("  PASS accPlus==plus (4,096 probes): " ++ fmtStats st)
            other ->
                error (label ++ " accPlus==plus (4,096) unexpected: " ++ show other)

        outAcc16k <-
            runGpuEqualityBatch
                sess
                baseCfg{gbcProbes = 16384, gbcMaxSize = 20, gbcMaxSupersteps = 4096}
                [GpuNat True, GpuNat True]
                accPlusVsPlusProg
        case outAcc16k of
            GpuBatchPassed st ->
                putStrLn ("  PASS accPlus==plus (16,384 probes): " ++ fmtStats st)
            other ->
                error (label ++ " accPlus==plus (16,384) unexpected: " ++ show other)

        -- 2. Positive parity: Word32 algebraic identity (16,384 probes on all backends)
        outXor16k <-
            runGpuEqualityBatch
                sess
                baseCfg{gbcProbes = 16384}
                [GpuWord32]
                word32XorIdentityProg
        case outXor16k of
            GpuBatchPassed st ->
                putStrLn ("  PASS word32XorSelf==0 (16,384 probes): " ++ fmtStats st)
            other ->
                error (label ++ " word32XorSelf==0 unexpected: " ++ show other)

        -- 3. Counterexample refutation: subtleBugWord32 (fails ONLY at x == 12345) across 16,384 probes
        outBugW32 <-
            runGpuEqualityBatch
                sess
                baseCfg{gbcProbes = 16384}
                [GpuWord32]
                subtleBugWord32Prog
        case outBugW32 of
            GpuBatchCounterexample idx [PvWord32 w] st -> do
                assertGpu (label ++ " subtleBugWord32 counterexample == 12345") (idx == 12345 && w == 12345)
                putStrLn ("  PASS subtleBugWord32 refuted (x=12345, 16,384 probes): " ++ fmtStats st)
            other ->
                error (label ++ " subtleBugWord32 expected counterexample 12345, got: " ++ show other)

        -- 4. Counterexample refutation: subtleBugInt (fails ONLY at n == 5000) across 16,384 probes
        outBugInt <-
            runGpuEqualityBatch
                sess
                baseCfg{gbcProbes = 16384}
                [GpuInt]
                subtleBugIntProg
        case outBugInt of
            GpuBatchCounterexample idx [PvInt n] st -> do
                assertGpu (label ++ " subtleBugInt counterexample == 5000") (idx == 10000 && n == 5000)
                putStrLn ("  PASS subtleBugInt refuted (n=5000, 16,384 probes): " ++ fmtStats st)
            other ->
                error (label ++ " subtleBugInt expected counterexample 5000, got: " ++ show other)

        -- 5. Counterexample refutation: subtleBugNatPair (fails ONLY at m=37, n=41) across 4,096 probes (64x64 grid)
        outBugNat <-
            runGpuEqualityBatch
                sess
                baseCfg{gbcProbes = 4096, gbcMaxSize = 63, gbcMaxSupersteps = 4096}
                [GpuNat True, GpuNat True]
                subtleBugNatPairProg
        case outBugNat of
            GpuBatchCounterexample _ [PvNat m, PvNat n] st -> do
                assertGpu (label ++ " subtleBugNatPair counterexample == (37, 41)") (m == 37 && n == 41)
                putStrLn ("  PASS subtleBugNatPair refuted (m=37, n=41, 4,096 probes): " ++ fmtStats st)
            other ->
                error (label ++ " subtleBugNatPair expected counterexample (37, 41), got: " ++ show other)

        -- 6. Non-terminating loop cleanly returns GpuBatchInconclusive (no crash, safe fallback)
        outLoop <-
            runGpuEqualityBatch
                sess
                baseCfg{gbcProbes = 64, gbcMaxSupersteps = 128}
                [GpuWord32]
                divergingLoopProg
        case outLoop of
            GpuBatchInconclusive _ st ->
                putStrLn ("  PASS divergingLoop -> GpuBatchInconclusive (safe fallback): " ++ fmtStats st)
            other ->
                error (label ++ " divergingLoop expected Inconclusive, got: " ++ show other)

-- | Sequential Kleene baseline measuring 16,384 Kleene evalObsSample probes on host.
benchSequentialKleeneWord32 :: IO Double
benchSequentialKleeneWord32 = do
    t0 <- getMonotonicTimeNSec
    let go :: Word32 -> IO Word32
        go 16384 = pure 0
        go k = do
            tL <- evalObsSample 100000 obsApprox 4 (subtleBugWord32 k)
            tR <- evalObsSample 100000 obsApprox 4 k
            if tL /= tR
                then pure k
                else go (k + 1)
    found <- go 0
    t1 <- getMonotonicTimeNSec
    assertGpu "sequential Kleene finds 12345" (found == 12345)
    let ms = fromIntegral (t1 - t0) * 1.0e-6
    putStrLn (printf "  BENCH Sequential Kleene evalObsSample (0..12345): %.3f ms (found x=%d)" ms found)
    pure ms

runGpuBatchTests :: IO ()
runGpuBatchTests = do
    hSetBuffering stdout LineBuffering
    putStrLn "=== Opt-In GPU / AVX-512 Batch Kleene Falsifier Tests ==="

    -- 1. Plugin option parsing for GPU/AVX-512 flags
    assertGpu
        "parsePluginOpts gpu-batch + gpu-probes"
        ( parsePluginOpts ["gpu-batch,gpu-probes=4096"]
            == Right
                PluginOpts
                    { poConfig = defaultObsConfig
                    , poPolicy = ExplicitOnly
                    , poWarnAssume = False
                    , poBackend = BackendGpuAuto
                    , poGpuProbes = 4096
                    }
        )
    assertGpu
        "parsePluginOpts backend=cuda"
        (fmap poBackend (parsePluginOpts ["backend=cuda"]) == Right BackendGpuCUDA)
    assertGpu
        "parsePluginOpts backend=avx512"
        (fmap poBackend (parsePluginOpts ["backend=avx512"]) == Right BackendGpuAVX512)
    assertGpu
        "parsePluginOpts backend=cpu"
        (fmap poBackend (parsePluginOpts ["backend=cpu"]) == Right BackendGpuCPU)
    assertGpu
        "parsePluginOpts backend=bytecode"
        (fmap poBackend (parsePluginOpts ["backend=bytecode"]) == Right BackendBytecode)

    -- 2. Host decodeProbeInputs deterministic sanity checks
    assertGpu
        "decodeProbeInputs Word32 linear sweep"
        (decodeProbeInputs 0 20 16384 [GpuWord32] 12345 == [PvWord32 12345])
    assertGpu
        "decodeProbeInputs Int zigzag"
        ( decodeProbeInputs 0 20 16384 [GpuInt] 0 == [PvInt 0]
            && decodeProbeInputs 0 20 16384 [GpuInt] 1 == [PvInt (-1)]
            && decodeProbeInputs 0 20 16384 [GpuInt] 2 == [PvInt 1]
            && decodeProbeInputs 0 20 16384 [GpuInt] 10000 == [PvInt 5000]
        )
    assertGpu
        "decodeProbeInputs Nat pair 64x64 grid"
        (decodeProbeInputs 0 63 4096 [GpuNat True, GpuNat True] (41 * 64 + 37) == [PvNat 37, PvNat 41])

    -- 3. Priority-seeded shrink confirmation test via runObsSeededLoop
    seededOut <-
        runObsSeededLoop
            (setTests 20 (setTimeoutUs 100000 totalObsConfig))
            Nothing
            (const (pure GuardHolds))
            obsGenPartial
            obsShrink
            (\x -> "x = " ++ obsShow x)
            obsApprox
            subtleBugWord32
            id
            12346
            (12345 :: Word32)
    assertGpu
        ("runObsSeededLoop confirms subtleBugWord32 12345, got: " ++ seededOut)
        ("FAIL:" `isPrefixOf` seededOut && "x = 12345" `isInfixOf` seededOut)

    seededIntOut <-
        runObsSeededLoop
            (setTests 20 (setTimeoutUs 100000 totalObsConfig))
            Nothing
            (const (pure GuardHolds))
            obsGenPartial
            obsShrink
            (\n -> "n = " ++ obsShow n)
            obsApprox
            subtleBugInt
            id
            10001
            (5000 :: Int)
    assertGpu
        ("runObsSeededLoop confirms subtleBugInt 5000, got: " ++ seededIntOut)
        ("FAIL:" `isPrefixOf` seededIntOut && "n = 5000" `isInfixOf` seededIntOut)

    -- 4. Sequential Kleene baseline vs Pure CPU vs AVX-512 vs CUDA
    _ <- benchSequentialKleeneWord32
    runBackendSuite "Pure CPU" CPU
    forM_ supportedBackends $ \bk ->
        case bk of
            BackendAVX512 -> runBackendSuite "Live AVX512" AVX512
            BackendCUDA -> runBackendSuite "Live CUDA" CUDA
            BackendWGSL -> runBackendSuite "Live WebGPU" WebGPU

    -- 5. End-to-end compile-time plugin tests (GpuBatchPluginTests.hs)
    let two = Succ (Succ Zero)
        one = Succ Zero
        w42 = 42 :: Word32
        w17 = 17 :: Word32
        w25 = 25 :: Word32
    () <- case gpuAccPlusLaw two one of Refl -> pure ()
    () <- case gpuWord32XorLaw w42 of Refl -> pure ()
    () <- case gpuWord32CommLaw w17 w25 of Refl -> pure ()
    () <- case projectEq (gpuFallbackRBTree one two E) of Refl -> pure ()
    () <- case gpuFallbackUnfoldLazy two one of Refl -> pure ()
    assertDeferred "badGpuSubtleWord32" (badGpuSubtleWord32 0)
    assertDeferred "badGpuSubtleInt" (badGpuSubtleInt 0)
    assertDeferred "badGpuFallbackAccPartial" badGpuFallbackAccPartial
    assertDeferred "badGpuFallbackLoop" badGpuFallbackLoop

    putStrLn "=== Opt-In GPU / AVX-512 Batch Tests: ALL PASSED ==="
