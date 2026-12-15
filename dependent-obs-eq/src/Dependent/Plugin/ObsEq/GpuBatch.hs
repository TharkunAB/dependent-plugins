{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE LambdaCase #-}

{- |
Module      : Dependent.Plugin.ObsEq.GpuBatch
Description : Opt-in GPU and AVX-512 batch Kleene falsification backend
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Compile-time Core translator and batched Geometry of Interaction / Lafont
Interaction Net falsification engine for "Dependent.Plugin.ObsEq".

Enable this module by building @dependent-obs-eq@ with @-f+gpu@ (which adds a
dependency on @dependent-gpu@). The module translates pure, total GHC Core and
certified @SourceTable@ equations over @Word32@, @Int@, @Bool@, and Peano @Nat@
types into a single batched 'FProg' that evaluates @lhs(x) == rhs(x)@ across
@1,024@ to @65,536@ deterministic probes in one device launch (@CUDA@,
@AVX512@, @WebGPU@, or chunked pure @CPU@).

Any counterexample index discovered on the device decodes deterministically on
the host and passes into the standard Kleene confirmation and shrink loop so
false positives cannot occur and @UnivCo@ generation remains unchanged.
Unsupported constructs (partial functions, @IO@, polymorphic class constraints,
unsupported datatypes, or non-terminating loops) fall back transparently to the
bytecode Kleene evaluator.
-}
module Dependent.Plugin.ObsEq.GpuBatch (
    -- * Configuration, value kinds, and outcomes
    GoIBackend (..),
    GpuValKind (..),
    GpuProbeVal (..),
    GpuBatchConfig (..),
    defaultGpuBatchConfig,
    GpuBatchStats (..),
    GpuBatchOutcome (..),

    -- * Reusable sessions and plugin worker lifecycle
    GpuBatchSession,
    withGpuBatchSession,
    sessionResolvedBackend,
    GpuBatchWorker,
    startGpuBatchWorker,
    runOnGpuBatchWorker,
    shutdownGpuBatchWorker,

    -- * Deterministic probe generation and batch execution
    decodeProbeInputs,
    wrapProbeHarness,
    mkEqualityCheckFExpr,
    runGpuEqualityBatch,
    runGpuEqualityBatchOnce,

    -- * GHC Core and SourceTable translation
    CoreParamInfo (..),
    CompiledGpuGoal (..),
    classifyGpuValKind,
    translateGoalToFProg,
    buildProbeEnvCoreExpr,
) where

import Control.Concurrent (
    MVar,
    forkIO,
    forkOS,
    newEmptyMVar,
    putMVar,
    rtsSupportsBoundThreads,
    takeMVar,
 )
import Control.Exception (SomeException)
import Control.Exception qualified as Exc
import Control.Monad (forM, when)
import Data.Bits (shiftL, shiftR, xor, (.&.))
import Data.GPU.GoI (GoIBackend (..), superoptFProg)
import Data.GPU.INet.Bridge (
    FlatINet (..),
    epNone,
    packEp,
    tagCon,
    tagNum,
    tagRef,
    tagRoot,
 )
import Data.GPU.INet.Compile (
    CombLoweringMode (..),
    FExpr (..),
    FOp (..),
    FProg (..),
    compileBatchProgramsWith,
    compileProgramWith,
    evalFOp,
 )
import Data.GPU.Runtime.Native (
    Backend (..),
    INetProg,
    INetRootResult (..),
    execINetRoots,
    supportedBackends,
    withGpuCtx,
    withINetProg,
 )
import Data.Int (Int32)
import Data.List (isPrefixOf)
import Data.Map.Strict qualified as Map
import Data.Nat.Dependent qualified as DepNat
import Data.Set qualified as Set
import Data.Word (Word32, Word64)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Core.Coercion.Axiom (
    closedTyFamCoAxiom_maybe,
    coAxBranchCoVars,
    coAxBranchLHS,
    coAxBranchRHS,
    coAxiomBranches,
    fromBranches,
 )
import GHC.Core.Multiplicity (scaledThing)
import GHC.Core.Predicate (isDictId)
import GHC.Core.TyCo.Rep (Coercion (..), TyLit (..), Type (..))
import GHC.Platform (Platform)
import GHC.Plugins hiding ((<>))
import GHC.Types.Unique (getKey)

{- Note [Device-side deterministic probes and zero-false-positive fallback]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
To evaluate 1,024 to 65,536 probes in one device launch without host-side
graph bloat:

1. 'wrapProbeHarness' emits one closed template @$obs_probe :: Word32 -> Word32@
   that derives each parameter value deterministically from the 32-bit probe
   index using pure 32-bit ALU operations ('mixW32F' and 'zigzagW32F'),
   converts @Bool@ and Peano @Nat@ parameters on the device, evaluates @lhs@
   and @rhs@, and returns @0@ on agreement or @1@ on mismatch.
2. 'packProbeBatchNet' compiles the shared template book once via
   'compileProgramWith' and replicates the 4-cell root wrapper
   (@ROOT@, @CON/APP@, @REF $obs_probe@, @NUM i@) linearly for all probes,
   falling back to 'compileBatchProgramsWith' if the compiled shape differs.
3. On pure Haskell 'CPU', 'runGpuEqualityBatch' evaluates the exact same
   wrapped 'FProg' with a step-bounded strict evaluator using
   'Data.GPU.INet.Compile.evalFOp' and stops at the first counterexample.
   Native 'CUDA', 'AVX512', and 'WebGPU' execute the entire batch in one
   device dispatch via 'execINetRoots'.
4. Every counterexample index is decoded by 'decodeProbeInputs' (which mirrors
   'wrapProbeHarness' bit-for-bit) and confirmed + shrunk by the existing
   bytecode Kleene loop. Any unreduced root (tag /= 'tagNum') yields
   'GpuBatchInconclusive' and falls back transparently to bytecode.
-}

--------------------------------------------------------------------------------
-- Configuration, Value Kinds, and Outcomes
--------------------------------------------------------------------------------

-- | Scalar and structural boundary value kinds supported by the batch engine.
data GpuValKind
    = -- | Unsigned 32-bit word (@Word32@), bit-exact on device and host.
      GpuWord32
    | {- | Signed machine integer (@Int@), evaluated in 32-bit two's complement on
      device and confirmed on the host.
      -}
      GpuInt
    | -- | Boolean (@Bool@), pure Scott-encoded (@False = \\f t -> f@, @True = \\f t -> t@).
      GpuBool
    | {- | Peano natural datatype. The 'Bool' is 'True' when the nullary zero
      constructor has constructor index @0@ (standard @Zero | Succ Nat@).
      -}
      GpuNat !Bool
    deriving (Eq, Ord, Show)

-- | Concrete host-side probe value reconstructed from a failing batch index.
data GpuProbeVal
    = -- | Concrete @Word32@ probe value.
      PvWord32 !Word32
    | -- | Concrete signed 32-bit @Int@ probe value.
      PvInt !Int32
    | -- | Concrete @Bool@ probe value.
      PvBool !Bool
    | -- | Concrete Peano @Nat@ depth.
      PvNat !Word32
    deriving (Eq, Ord, Show)

-- | Execution parameters for a single GPU or AVX-512 equality batch.
data GpuBatchConfig = GpuBatchConfig
    { gbcBackend :: !GoIBackend
    -- ^ Requested execution backend ('Auto', 'CUDA', 'AVX512', 'WebGPU', or 'CPU').
    , gbcProbes :: !Int
    -- ^ Number of probes to evaluate per batch (clamped to @[1 .. 65536]@).
    , gbcSeed :: !Word32
    -- ^ Deterministic seed mixed into hashed probes.
    , gbcMaxSize :: !Word32
    -- ^ Upper size guidance for Peano 'Nat' probe bounds.
    , gbcMaxSupersteps :: !Int
    -- ^ Maximum parallel Interaction Calculus supersteps per dispatch.
    , gbcSuperopt :: !Bool
    -- ^ Apply 'superoptFProg' linear contraction before compiling the net.
    }
    deriving (Eq, Show)

-- | Default batch configuration: 'Auto' backend, @16384@ probes, @4096@ supersteps.
defaultGpuBatchConfig :: GpuBatchConfig
defaultGpuBatchConfig =
    GpuBatchConfig
        { gbcBackend = Auto
        , gbcProbes = 16384
        , gbcSeed = 0
        , gbcMaxSize = 20
        , gbcMaxSupersteps = 4096
        , gbcSuperopt = True
        }

-- | Timing and reduction telemetry returned for each batch run.
data GpuBatchStats = GpuBatchStats
    { gbsBackend :: !GoIBackend
    -- ^ Resolved backend that executed the batch.
    , gbsProbes :: !Int
    -- ^ Number of probes scheduled in the batch.
    , gbsDeviceMs :: !Double
    -- ^ Device kernel reduction time in milliseconds (or CPU reduction time).
    , gbsE2EMs :: !Double
    -- ^ End-to-end batch execution time in milliseconds (including arena pack and gather).
    , gbsSupersteps :: !Int
    -- ^ Parallel Interaction Calculus supersteps executed.
    , gbsInteractions :: !Int
    -- ^ Total Lafont interactions performed.
    }
    deriving (Eq, Show)

-- | Outcome of one batched GPU or AVX-512 observational equality check.
data GpuBatchOutcome
    = -- | Every probe reduced to @0@ (equal) within the superstep limit.
      GpuBatchPassed !GpuBatchStats
    | -- | Probe @idx@ reduced to a nonzero mismatch with decoded concrete inputs.
      GpuBatchCounterexample !Int ![GpuProbeVal] !GpuBatchStats
    | -- | At least one probe did not reduce to a scalar verdict; fall back to bytecode.
      GpuBatchInconclusive !String !GpuBatchStats
    deriving (Eq, Show)

--------------------------------------------------------------------------------
-- Reusable Session and Bound-Thread Plugin Worker
--------------------------------------------------------------------------------

-- | Reusable execution session holding a compiled native 'INetProg' handle.
data GpuBatchSession = GpuBatchSession
    { gbsResolved :: !GoIBackend
    , gbsINetProg :: !(Maybe INetProg)
    }

-- | Return the concrete backend active in a 'GpuBatchSession'.
sessionResolvedBackend :: GpuBatchSession -> GoIBackend
sessionResolvedBackend = gbsResolved

probeNativeBackend :: Backend -> IO Bool
probeNativeBackend b
    | b `notElem` supportedBackends = pure False
    | otherwise = do
        res <- Exc.try (withGpuCtx b (\_ _ -> pure ())) :: IO (Either SomeException ())
        pure (either (const False) (const True) res)

resolveNativeBackend :: GoIBackend -> IO (Either String (GoIBackend, Maybe Backend))
resolveNativeBackend CPU = pure (Right (CPU, Nothing))
resolveNativeBackend CUDA =
    if BackendCUDA `elem` supportedBackends
        then do
            ok <- probeNativeBackend BackendCUDA
            if ok
                then pure (Right (CUDA, Just BackendCUDA))
                else pure (Left "CUDA backend compiled in, but no usable CUDA device was found")
        else pure (Left "requested CUDA backend, but dependent-gpu was built without -f+cuda")
resolveNativeBackend AVX512 =
    if BackendAVX512 `elem` supportedBackends
        then do
            ok <- probeNativeBackend BackendAVX512
            if ok
                then pure (Right (AVX512, Just BackendAVX512))
                else pure (Left "AVX-512 backend compiled in, but initialization failed")
        else pure (Left "requested AVX512 backend, but dependent-gpu was built without -f+avx512")
resolveNativeBackend WebGPU =
    if BackendWGSL `elem` supportedBackends
        then do
            ok <- probeNativeBackend BackendWGSL
            if ok
                then pure (Right (WebGPU, Just BackendWGSL))
                else pure (Left "WebGPU backend compiled in, but initialization failed")
        else pure (Left "requested WebGPU backend, but dependent-gpu was built without -f+wgpu")
resolveNativeBackend Auto = go [(CUDA, BackendCUDA), (AVX512, BackendAVX512), (WebGPU, BackendWGSL)]
  where
    go [] = pure (Right (CPU, Nothing))
    go ((gb, nb) : rest) = do
        ok <- probeNativeBackend nb
        if ok then pure (Right (gb, Just nb)) else go rest

{- | Open a reusable 'GpuBatchSession' for @backend@, compiling native kernels
once and releasing all device resources on exit.
-}
withGpuBatchSession :: GoIBackend -> (GpuBatchSession -> IO a) -> IO a
withGpuBatchSession reqBackend action = do
    resolved <- resolveNativeBackend reqBackend
    case resolved of
        Left err -> error ("Dependent.Plugin.ObsEq.GpuBatch: " ++ err)
        Right (gb, Nothing) -> action (GpuBatchSession gb Nothing)
        Right (gb, Just nb) ->
            withGpuCtx nb $ \ctx _ ->
                withINetProg ctx $ \prog _ ->
                    action (GpuBatchSession gb (Just prog))

data WorkerReq = WorkerReq
    { wrConfig :: !GpuBatchConfig
    , wrParams :: ![GpuValKind]
    , wrProg :: !FProg
    , wrReply :: !(MVar (Either String GpuBatchOutcome))
    }

{- | Dedicated bound-thread worker that keeps one 'GpuBatchSession' alive
across multiple 'TcPlugin' solver passes while preserving CUDA context thread
affinity.
-}
data GpuBatchWorker = GpuBatchWorker
    { gbwReq :: !(MVar (Maybe WorkerReq))
    , gbwDone :: !(MVar ())
    , gbwBackend :: !GoIBackend
    }

spawnBoundIfSupported :: IO () -> IO ()
spawnBoundIfSupported act
    | rtsSupportsBoundThreads = () <$ forkOS act
    | otherwise = () <$ forkIO act

{- | Start a dedicated 'GpuBatchWorker' for @reqBackend@. Returns @Left err@ if
the requested native backend cannot initialize so callers can fall back cleanly.
-}
startGpuBatchWorker :: GoIBackend -> IO (Either String GpuBatchWorker)
startGpuBatchWorker reqBackend = do
    reqVar <- newEmptyMVar
    doneVar <- newEmptyMVar
    initVar <- newEmptyMVar
    spawnBoundIfSupported $ do
        initRes <- Exc.try (resolveNativeBackend reqBackend) :: IO (Either SomeException (Either String (GoIBackend, Maybe Backend)))
        case initRes of
            Left exn -> do
                putMVar initVar (Left (show exn))
                putMVar doneVar ()
            Right (Left err) -> do
                putMVar initVar (Left err)
                putMVar doneVar ()
            Right (Right (gb, Nothing)) -> do
                putMVar initVar (Right gb)
                serveLoop (GpuBatchSession gb Nothing) reqVar
                putMVar doneVar ()
            Right (Right (gb, Just nb)) -> do
                runRes <-
                    Exc.try $
                        withGpuCtx nb $ \ctx _ ->
                            withINetProg ctx $ \prog _ -> do
                                putMVar initVar (Right gb)
                                serveLoop (GpuBatchSession gb (Just prog)) reqVar
                case runRes of
                    Left (exn :: SomeException) -> do
                        _ <- tryPutInit initVar (Left (show exn))
                        putMVar doneVar ()
                    Right () -> putMVar doneVar ()
    mbInit <- takeMVar initVar
    case mbInit of
        Left err -> do
            takeMVar doneVar
            pure (Left err)
        Right resolved ->
            pure (Right (GpuBatchWorker reqVar doneVar resolved))
  where
    tryPutInit mv v = do
        _ <- Exc.try (putMVar mv v) :: IO (Either SomeException ())
        pure ()

    serveLoop :: GpuBatchSession -> MVar (Maybe WorkerReq) -> IO ()
    serveLoop sess reqVar = do
        mbReq <- takeMVar reqVar
        case mbReq of
            Nothing -> pure ()
            Just req -> do
                res <-
                    Exc.try (runGpuEqualityBatch sess (wrConfig req) (wrParams req) (wrProg req)) ::
                        IO (Either SomeException GpuBatchOutcome)
                putMVar (wrReply req) (either (Left . show) Right res)
                serveLoop sess reqVar

-- | Submit one equality batch to a running 'GpuBatchWorker'.
runOnGpuBatchWorker ::
    GpuBatchWorker ->
    GpuBatchConfig ->
    [GpuValKind] ->
    FProg ->
    IO (Either String GpuBatchOutcome)
runOnGpuBatchWorker worker cfg params prog = do
    replyVar <- newEmptyMVar
    putMVar (gbwReq worker) (Just (WorkerReq cfg{gbcBackend = gbwBackend worker} params prog replyVar))
    takeMVar replyVar

-- | Shut down a 'GpuBatchWorker' and wait until all native resources are freed.
shutdownGpuBatchWorker :: GpuBatchWorker -> IO ()
shutdownGpuBatchWorker worker = do
    putMVar (gbwReq worker) Nothing
    takeMVar (gbwDone worker)

--------------------------------------------------------------------------------
-- Deterministic Probe Schedule (Host <-> Device Parity)
--------------------------------------------------------------------------------

mixW32Host :: Word32 -> Word32
mixW32Host x0 =
    let x1 = (x0 `xor` (x0 `shiftR` 16)) * 0x85EBCA6B
        x2 = (x1 `xor` (x1 `shiftR` 13)) * 0xC2B2AE35
     in x2 `xor` (x2 `shiftR` 16)

mixW32F :: String -> FExpr -> FExpr
mixW32F tag x0 =
    let m1 = "$m1_" ++ tag
        m2 = "$m2_" ++ tag
     in FLet m1 (FOp2 FMul (FOp2 FXor x0 (FOp2 FShr x0 (FNum 16))) (FNum 0x85EBCA6B))
            $ FLet m2 (FOp2 FMul (FOp2 FXor (FVar m1) (FOp2 FShr (FVar m1) (FNum 13))) (FNum 0xC2B2AE35))
            $ FOp2 FXor (FVar m2) (FOp2 FShr (FVar m2) (FNum 16))

zigzagHost :: Word32 -> Word32
zigzagHost u = (u `shiftR` 1) `xor` (0 - (u .&. 1))

zigzagF :: FExpr -> FExpr
zigzagF u =
    FOp2 FXor (FOp2 FShr u (FNum 1)) (FOp2 FSub (FNum 0) (FOp2 FAnd u (FNum 1)))

isNatKind :: GpuValKind -> Bool
isNatKind (GpuNat _) = True
isNatKind _ = False

natMaskFor1 :: Word32 -> Word32
natMaskFor1 maxSz
    | maxSz >= 64 = 127
    | otherwise = 63

natBitsFor2 :: Word32 -> Int -> Word32
natBitsFor2 maxSz nProbes
    | maxSz >= 32 && nProbes >= 4096 = 6
    | maxSz >= 16 && nProbes >= 1024 = 5
    | otherwise = 4

rawParamHost :: Word32 -> Word32 -> Int -> [GpuValKind] -> Int -> Word32 -> Word32
rawParamHost seed maxSz nProbes kinds j i =
    let nP = fromIntegral (max 1 nProbes) :: Word32
        k = length kinds
        kind = case drop j kinds of
            x : _ -> x
            [] -> GpuWord32
        hashInput = i + fromIntegral j * 0x9E3779B9 + seed * 0x85EBCA6B + 1
     in case k of
            1 ->
                let linLim = if nP > 256 then nP - 256 else nP
                 in case kind of
                        GpuWord32 ->
                            if i < linLim
                                then i
                                else mixW32Host (i + seed * 0x9E3779B9 + 1)
                        GpuInt ->
                            if i < linLim
                                then zigzagHost i
                                else zigzagHost (mixW32Host (i + seed * 0x9E3779B9 + 1) .&. 0xFFFF)
                        GpuBool -> i .&. 1
                        GpuNat _ -> i .&. natMaskFor1 maxSz
            2 ->
                if all isNatKind kinds
                    then
                        let bits = natBitsFor2 maxSz nProbes
                            mask = (1 `shiftL` fromIntegral bits) - 1
                            gridSz = 1 `shiftL` fromIntegral (2 * bits)
                         in if i < gridSz
                                then if j == 0 then i .&. mask else (i `shiftR` fromIntegral bits) .&. mask
                                else mixW32Host hashInput .&. mask
                    else
                        if i < 1024
                            then
                                let u = if j == 0 then i .&. 31 else (i `shiftR` 5) .&. 31
                                 in case kind of
                                        GpuWord32 -> u
                                        GpuInt -> zigzagHost u
                                        GpuBool -> u .&. 1
                                        GpuNat _ -> u .&. 31
                            else
                                let h = mixW32Host hashInput
                                 in case kind of
                                        GpuWord32 -> if (i .&. 1) == 0 then h .&. 0xFFFF else h
                                        GpuInt -> zigzagHost (h .&. 0xFFFF)
                                        GpuBool -> h .&. 1
                                        GpuNat _ -> h .&. 31
            _ ->
                let h = mixW32Host hashInput
                 in case kind of
                        GpuWord32 ->
                            if i < 1024
                                then h .&. 63
                                else if (i .&. 1) == 0 then h .&. 0xFFFF else h
                        GpuInt ->
                            if i < 1024
                                then zigzagHost (h .&. 63)
                                else zigzagHost (h .&. 0xFFFF)
                        GpuBool -> h .&. 1
                        GpuNat _ -> h .&. 15

rawParamF :: Word32 -> Word32 -> Int -> [GpuValKind] -> Int -> FExpr -> FExpr
rawParamF seed maxSz nProbes kinds j iExpr =
    let nP = fromIntegral (max 1 nProbes) :: Word32
        k = length kinds
        tag = show j
        kind = case drop j kinds of
            x : _ -> x
            [] -> GpuWord32
        hashConst = fromIntegral j * 0x9E3779B9 + seed * 0x85EBCA6B + 1 :: Word32
        hashExpr = mixW32F tag (FOp2 FAdd iExpr (FNum hashConst))
        hv = "$h_" ++ tag
        uv = "$u_" ++ tag
     in case k of
            1 ->
                let linLim = if nP > 256 then nP - 256 else nP
                    seedOff = seed * 0x9E3779B9 + 1 :: Word32
                    h1 = mixW32F tag (FOp2 FAdd iExpr (FNum seedOff))
                 in case kind of
                        GpuWord32 ->
                            FIf (FOp2 FLt iExpr (FNum linLim)) iExpr h1
                        GpuInt ->
                            FIf
                                (FOp2 FLt iExpr (FNum linLim))
                                (zigzagF iExpr)
                                (FLet hv (FOp2 FAnd h1 (FNum 0xFFFF)) (zigzagF (FVar hv)))
                        GpuBool ->
                            FOp2 FAnd iExpr (FNum 1)
                        GpuNat _ ->
                            FOp2 FAnd iExpr (FNum (natMaskFor1 maxSz))
            2 ->
                if all isNatKind kinds
                    then
                        let bits = natBitsFor2 maxSz nProbes
                            mask = (1 `shiftL` fromIntegral bits) - 1 :: Word32
                            gridSz = 1 `shiftL` fromIntegral (2 * bits) :: Word32
                            gridVal =
                                if j == 0
                                    then FOp2 FAnd iExpr (FNum mask)
                                    else FOp2 FAnd (FOp2 FShr iExpr (FNum bits)) (FNum mask)
                         in FIf
                                (FOp2 FLt iExpr (FNum gridSz))
                                gridVal
                                (FOp2 FAnd hashExpr (FNum mask))
                    else
                        let uExpr =
                                if j == 0
                                    then FOp2 FAnd iExpr (FNum 31)
                                    else FOp2 FAnd (FOp2 FShr iExpr (FNum 5)) (FNum 31)
                            smallVal = case kind of
                                GpuWord32 -> uExpr
                                GpuInt -> FLet uv uExpr (zigzagF (FVar uv))
                                GpuBool -> FOp2 FAnd uExpr (FNum 1)
                                GpuNat _ -> FOp2 FAnd uExpr (FNum 31)
                            bigVal = FLet hv hashExpr $ case kind of
                                GpuWord32 ->
                                    FIf (FOp2 FAnd iExpr (FNum 1)) (FVar hv) (FOp2 FAnd (FVar hv) (FNum 0xFFFF))
                                GpuInt ->
                                    FLet (hv ++ "m") (FOp2 FAnd (FVar hv) (FNum 0xFFFF)) (zigzagF (FVar (hv ++ "m")))
                                GpuBool ->
                                    FOp2 FAnd (FVar hv) (FNum 1)
                                GpuNat _ ->
                                    FOp2 FAnd (FVar hv) (FNum 31)
                         in FIf (FOp2 FLt iExpr (FNum 1024)) smallVal bigVal
            _ ->
                FLet hv hashExpr $ case kind of
                    GpuWord32 ->
                        FIf
                            (FOp2 FLt iExpr (FNum 1024))
                            (FOp2 FAnd (FVar hv) (FNum 63))
                            (FIf (FOp2 FAnd iExpr (FNum 1)) (FVar hv) (FOp2 FAnd (FVar hv) (FNum 0xFFFF)))
                    GpuInt ->
                        FIf
                            (FOp2 FLt iExpr (FNum 1024))
                            (FLet (hv ++ "s") (FOp2 FAnd (FVar hv) (FNum 63)) (zigzagF (FVar (hv ++ "s"))))
                            (FLet (hv ++ "b") (FOp2 FAnd (FVar hv) (FNum 0xFFFF)) (zigzagF (FVar (hv ++ "b"))))
                    GpuBool ->
                        FOp2 FAnd (FVar hv) (FNum 1)
                    GpuNat _ ->
                        FOp2 FAnd (FVar hv) (FNum 15)

{- | Decode the exact concrete parameter values that the device evaluates at
probe index @idx@. Matches 'wrapProbeHarness' bit-for-bit.
-}
decodeProbeInputs :: Word32 -> Word32 -> Int -> [GpuValKind] -> Int -> [GpuProbeVal]
decodeProbeInputs seed maxSz nProbes kinds idx =
    let i = fromIntegral idx :: Word32
     in [ decodeOne kind (rawParamHost seed maxSz nProbes kinds j i)
        | (j, kind) <- zip [0 :: Int ..] kinds
        ]
  where
    decodeOne GpuWord32 w = PvWord32 w
    decodeOne GpuInt w = PvInt (fromIntegral w)
    decodeOne GpuBool w = PvBool ((w .&. 1) /= 0)
    decodeOne (GpuNat _) w = PvNat w

scottFalse :: FExpr
scottFalse = FLam "$bf" (FLam "$bt" (FVar "$bf"))

scottTrue :: FExpr
scottTrue = FLam "$bf" (FLam "$bt" (FVar "$bt"))

scottZero :: FExpr
scottZero = FLam "$nz" (FLam "$ns" (FVar "$nz"))

scottSucc :: FExpr -> FExpr
scottSucc n = FLam "$nz" (FLam "$ns" (FApp (FVar "$ns") n))

scottZeroFlipped :: FExpr
scottZeroFlipped = FLam "$ns" (FLam "$nz" (FVar "$nz"))

scottSuccFlipped :: FExpr -> FExpr
scottSuccFlipped n = FLam "$ns" (FLam "$nz" (FApp (FVar "$ns") n))

wordToNatDef :: Bool -> (String, FExpr)
wordToNatDef True =
    ( "$obs_w2nat_0"
    , FLam "$k" $
        FSwitch (FVar "$k") scottZero "$p" (scottSucc (FApp (FRef "$obs_w2nat_0") (FVar "$p")))
    )
wordToNatDef False =
    ( "$obs_w2nat_1"
    , FLam "$k" $
        FSwitch (FVar "$k") scottZeroFlipped "$p" (scottSuccFlipped (FApp (FRef "$obs_w2nat_1") (FVar "$p")))
    )

-- Linear in the second argument (zero DUP cells on @b@ during recursion).
eqNatDef :: Bool -> (String, FExpr)
eqNatDef True =
    ( "$obs_eq_nat_0"
    , FLam "$a" $
        FApp
            ( FApp
                (FVar "$a")
                (FLam "$b" (FApp (FApp (FVar "$b") (FNum 0)) (FLam "$_u" (FNum 1))))
            )
            ( FLam "$pa"
                $ FLam "$b"
                $ FApp
                    (FApp (FVar "$b") (FNum 1))
                    (FLam "$pb" (FApp (FApp (FRef "$obs_eq_nat_0") (FVar "$pa")) (FVar "$pb")))
            )
    )
eqNatDef False =
    ( "$obs_eq_nat_1"
    , FLam "$a" $
        FApp
            ( FApp
                (FVar "$a")
                ( FLam "$pa"
                    $ FLam "$b"
                    $ FApp
                        ( FApp
                            (FVar "$b")
                            (FLam "$pb" (FApp (FApp (FRef "$obs_eq_nat_1") (FVar "$pa")) (FVar "$pb")))
                        )
                        (FNum 1)
                )
            )
            (FLam "$b" (FApp (FApp (FVar "$b") (FLam "$_u" (FNum 1))) (FNum 0)))
    )

{- | Build an 'FExpr' returning @0@ when @lhs == rhs@ and @1@ when @lhs /= rhs@
for result kind @resKind@, together with any required helper definitions.
-}
mkEqualityCheckFExpr :: GpuValKind -> FExpr -> FExpr -> ([(String, FExpr)], FExpr)
mkEqualityCheckFExpr GpuWord32 lhsF rhsF =
    ([], FOp2 FXor (FNum 1) (FOp2 FEq lhsF rhsF))
mkEqualityCheckFExpr GpuInt lhsF rhsF =
    ([], FOp2 FXor (FNum 1) (FOp2 FEq lhsF rhsF))
mkEqualityCheckFExpr GpuBool lhsF rhsF =
    let obsB b = FApp (FApp b (FNum 0)) (FNum 1)
     in ([], FOp2 FXor (FNum 1) (FOp2 FEq (obsB lhsF) (obsB rhsF)))
mkEqualityCheckFExpr (GpuNat zeroIsTag0) lhsF rhsF =
    let def@(refNm, _) = eqNatDef zeroIsTag0
     in ([def], FApp (FApp (FRef refNm) lhsF) rhsF)

dedupFDefs :: [(String, FExpr)] -> [(String, FExpr)]
dedupFDefs = go Set.empty
  where
    go _ [] = []
    go seen ((k, v) : rest)
        | Set.member k seen = go seen rest
        | otherwise = (k, v) : go (Set.insert k seen) rest

{- | Wrap a @k@-argument equality-check 'FProg' (returning @0@ on equal and
nonzero on mismatch) into a closed unary @$obs_probe :: Word32 -> Word32@
harness that derives all @k@ inputs deterministically from the probe index.
-}
wrapProbeHarness :: Word32 -> Word32 -> Int -> [GpuValKind] -> FProg -> FProg
wrapProbeHarness seed maxSz nProbes kinds (FProg baseDefs predExpr)
    | null kinds = FProg (dedupFDefs (("$obs_probe", FLam "$idx" predExpr) : baseDefs)) (FRef "$obs_probe")
    | otherwise =
        let needNat0 = any (== GpuNat True) kinds
            needNat1 = any (== GpuNat False) kinds
            extraDefs =
                [wordToNatDef True | needNat0]
                    ++ [wordToNatDef False | needNat1]
                    ++ [("$obs_pred", predExpr)]
            paramExprs =
                [ convertParam kind (rawParamF seed maxSz nProbes kinds j (FVar "$idx"))
                | (j, kind) <- zip [0 :: Int ..] kinds
                ]
            probeBody = foldl' FApp (FRef "$obs_pred") paramExprs
            probeDef = ("$obs_probe", FLam "$idx" probeBody)
            allDefs = dedupFDefs (baseDefs ++ extraDefs ++ [probeDef])
         in FProg allDefs (FRef "$obs_probe")
  where
    convertParam GpuWord32 wE = wE
    convertParam GpuInt wE = wE
    convertParam GpuBool wE = FIf wE scottTrue scottFalse
    convertParam (GpuNat True) wE = FApp (FRef "$obs_w2nat_0") wE
    convertParam (GpuNat False) wE = FApp (FRef "$obs_w2nat_1") wE

--------------------------------------------------------------------------------
-- Fast FlatINet Batch Assembly and Execution
--------------------------------------------------------------------------------

intToDepNat :: Int -> DepNat.Nat
intToDepNat n = go n DepNat.Zero
  where
    go !k acc
        | k <= 0 = acc
        | otherwise = go (k - 1) (DepNat.Succ acc)

depNatToInt :: DepNat.Nat -> Int
depNatToInt = go 0
  where
    go !acc DepNat.Zero = acc
    go !acc (DepNat.Succ k) = go (acc + 1) k

{- | Build a batched 'FlatINet' for probe indices @probeIndices@ by compiling
the shared template book once and replicating the 4-cell root harness linearly.
Falls back to 'compileBatchProgramsWith' if the compiled live prefix shape
differs from @[tagRoot, tagCon, tagRef, tagNum]@.
-}
packProbeBatchNet :: [(String, FExpr)] -> [Word32] -> FlatINet
packProbeBatchNet defs probeIndices =
    let baseNet = compileProgramWith HardwarePrimops (FProg defs (FApp (FRef "$obs_probe") (FNum 0)))
        bookEnd = depNatToInt (fiBookEnd baseNet)
        liveTags = drop bookEnd (fiTags baseNet)
        livePorts = drop (bookEnd * 4) (fiPorts baseNet)
     in case (liveTags, drop 11 livePorts) of
            ([t0, t1, t2, t3], refPayload : _)
                | t0 == tagRoot && t1 == tagCon && t2 == tagRef && t3 == tagNum ->
                    let bookTags = take bookEnd (fiTags baseNet)
                        bookPorts = take (bookEnd * 4) (fiPorts baseNet)
                        nProbes = length probeIndices
                        totalCells = bookEnd + 4 * nProbes
                        rootCells = [fromIntegral (bookEnd + 4 * k) :: Word32 | k <- [0 .. nProbes - 1]]
                        buildLive [] _ = ([], [], [])
                        buildLive (pIdx : rest) !base =
                            let !r = fromIntegral base :: Word32
                                !app = fromIntegral (base + 1) :: Word32
                                !ref = fromIntegral (base + 2) :: Word32
                                !num = fromIntegral (base + 3) :: Word32
                                (ts, ps, as) = buildLive rest (base + 4)
                             in ( tagRoot : tagCon : tagRef : tagNum : ts
                                , packEp app 2
                                    : epNone
                                    : epNone
                                    : 0
                                    : packEp ref 0
                                    : packEp num 0
                                    : packEp r 0
                                    : 0
                                    : packEp app 0
                                    : epNone
                                    : epNone
                                    : refPayload
                                    : packEp app 1
                                    : epNone
                                    : epNone
                                    : pIdx
                                    : ps
                                , app : ref : as
                                )
                        (allLiveTags, allLivePorts, allActive) = buildLive probeIndices bookEnd
                     in FlatINet
                            { fiNumRoots = intToDepNat nProbes
                            , fiRootCells = rootCells
                            , fiBookEnd = fiBookEnd baseNet
                            , fiMaxTmpl = fiMaxTmpl baseNet
                            , fiNumCells = intToDepNat totalCells
                            , fiTags = bookTags ++ allLiveTags
                            , fiPorts = bookPorts ++ allLivePorts
                            , fiActive = allActive
                            , fiScalarCode = fiScalarCode baseNet
                            }
            _ ->
                compileBatchProgramsWith
                    HardwarePrimops
                    defs
                    [FApp (FRef "$obs_probe") (FNum pIdx) | pIdx <- probeIndices]

analyzeRoots ::
    Word32 ->
    Word32 ->
    Int ->
    [GpuValKind] ->
    Int ->
    [Word32] ->
    [Word32] ->
    GpuBatchStats ->
    GpuBatchOutcome
analyzeRoots seed maxSz totalProbes kinds baseIdx rTags rVals stats =
    case findMismatch baseIdx rTags rVals of
        Just failIdx ->
            let decoded = decodeProbeInputs seed maxSz totalProbes kinds failIdx
             in GpuBatchCounterexample failIdx decoded stats
        Nothing ->
            if all (== tagNum) rTags
                then GpuBatchPassed stats
                else
                    GpuBatchInconclusive
                        "at least one probe did not reduce to a scalar verdict within resource limits"
                        stats
  where
    findMismatch _ [] _ = Nothing
    findMismatch _ _ [] = Nothing
    findMismatch !idx (t : ts) (v : vs)
        | t == tagNum && v /= 0 = Just idx
        | otherwise = findMismatch (idx + 1) ts vs

data BoundedVal
    = BNum !Word32
    | BPair !BoundedVal !BoundedVal
    | BClo !(Int -> BoundedVal -> Maybe (BoundedVal, Int))

evalFProgProbeCPU :: Int -> Map.Map String FExpr -> Word32 -> Maybe (Word32, Int)
evalFProgProbeCPU maxFuel defMap probeIdx =
    case Map.lookup "$obs_probe" defMap of
        Nothing -> Nothing
        Just probeDef -> do
            (fnVal, f1) <- evalE maxFuel Map.empty probeDef
            case fnVal of
                BClo g -> do
                    (resVal, f2) <- g f1 (BNum probeIdx)
                    case resVal of
                        BNum w -> Just (w, maxFuel - f2)
                        _ -> Nothing
                _ -> Nothing
  where
    evalE :: Int -> Map.Map String BoundedVal -> FExpr -> Maybe (BoundedVal, Int)
    evalE !fuel _ _ | fuel <= 0 = Nothing
    evalE !fuel env expr = case expr of
        FVar x -> do
            v <- Map.lookup x env
            pure (v, fuel - 1)
        FLam x b ->
            pure (BClo (\f arg -> evalE (f - 1) (Map.insert x arg env) b), fuel - 1)
        FApp f a -> do
            (fv, f1) <- evalE (fuel - 1) env f
            case fv of
                BClo g -> do
                    (av, f2) <- evalE f1 env a
                    g f2 av
                _ -> Nothing
        FLet x r b -> do
            (rv, f1) <- evalE (fuel - 1) env r
            evalE f1 (Map.insert x rv env) b
        FPair a b -> do
            (va, f1) <- evalE (fuel - 1) env a
            (vb, f2) <- evalE f1 env b
            pure (BPair va vb, f2)
        FLetPair x y r b -> do
            (rv, f1) <- evalE (fuel - 1) env r
            case rv of
                BPair va vb -> evalE f1 (Map.insert x va (Map.insert y vb env)) b
                _ -> Nothing
        FNum w -> pure (BNum w, fuel - 1)
        FOp2 op a b -> do
            (va, f1) <- evalE (fuel - 1) env a
            (vb, f2) <- evalE f1 env b
            case (va, vb) of
                (BNum wa, BNum wb) -> pure (BNum (evalFOp op wa wb), f2)
                _ -> Nothing
        FSwitch s z p nz -> do
            (sv, f1) <- evalE (fuel - 1) env s
            case sv of
                BNum 0 -> evalE f1 env z
                BNum k -> evalE f1 (Map.insert p (BNum (k - 1)) env) nz
                _ -> Nothing
        FIf c t f -> do
            (cv, f1) <- evalE (fuel - 1) env c
            case cv of
                BNum 0 -> evalE f1 env f
                BNum _ -> evalE f1 env t
                _ -> Nothing
        FRef nm -> do
            rhs <- Map.lookup nm defMap
            evalE (fuel - 1) Map.empty rhs

{- | Execute a compiled @k@-argument equality-check 'FProg' (returning @0@ on
equal and nonzero on mismatch) across @gbcProbes cfg@ probes inside an open
'GpuBatchSession'.
-}
runGpuEqualityBatch ::
    GpuBatchSession ->
    GpuBatchConfig ->
    [GpuValKind] ->
    FProg ->
    IO GpuBatchOutcome
runGpuEqualityBatch sess cfg kinds rawPredProg = do
    t0 <- getMonotonicTimeNSec
    let nProbes = if null kinds then 1 else max 1 (min 65536 (gbcProbes cfg))
        harness0 = wrapProbeHarness (gbcSeed cfg) (gbcMaxSize cfg) nProbes kinds rawPredProg
        FProg allDefs _ = if gbcSuperopt cfg then superoptFProg harness0 else harness0
        maxSteps = max 64 (gbcMaxSupersteps cfg)
        resolvedBk = gbsResolved sess
    case gbsINetProg sess of
        Just inetProg -> do
            let probeIndices = [0 .. fromIntegral (nProbes - 1) :: Word32]
                net = packProbeBatchNet allDefs probeIndices
                initCells = depNatToInt (fiNumCells net)
                cellsPerLane
                    | any isNatKind kinds = max 1024 (fromIntegral (gbcMaxSize cfg) * 40)
                    | otherwise = 128
                maxCells = max 65536 (min 32000000 (initCells * 4 + nProbes * cellsPerLane))
                maxPairs = max 32768 (min 12000000 (initCells * 2 + nProbes * (cellsPerLane `div` 2)))
            eRR <- Exc.try (execINetRoots inetProg net maxCells maxPairs maxSteps) :: IO (Either SomeException INetRootResult)
            t1 <- getMonotonicTimeNSec
            let hostE2EMs = fromIntegral (t1 - t0) * 1.0e-6
            case eRR of
                Left exn ->
                    let stats =
                            GpuBatchStats
                                { gbsBackend = resolvedBk
                                , gbsProbes = nProbes
                                , gbsDeviceMs = 0.0
                                , gbsE2EMs = hostE2EMs
                                , gbsSupersteps = 0
                                , gbsInteractions = 0
                                }
                     in pure (GpuBatchInconclusive ("device arena limit or dispatch error: " ++ show exn) stats)
                Right rr ->
                    let stats =
                            GpuBatchStats
                                { gbsBackend = resolvedBk
                                , gbsProbes = nProbes
                                , gbsDeviceMs = irrGpuMs rr
                                , gbsE2EMs = hostE2EMs
                                , gbsSupersteps = irrSupersteps rr
                                , gbsInteractions = irrInteractions rr
                                }
                     in pure (analyzeRoots (gbcSeed cfg) (gbcMaxSize cfg) nProbes kinds 0 (irrRootTags rr) (irrRootVals rr) stats)
        Nothing -> do
            let defMap = Map.fromList allDefs
                perProbeFuel = max 2000 (maxSteps * 32)
            runCpuLoop t0 defMap nProbes perProbeFuel resolvedBk 0 0 0
  where
    runCpuLoop !tStart defMap nProbes perProbeFuel resolvedBk !idx !maxUsed !totUsed
        | idx >= nProbes = do
            tEnd <- getMonotonicTimeNSec
            let ms = fromIntegral (tEnd - tStart) * 1.0e-6
                stats =
                    GpuBatchStats
                        { gbsBackend = resolvedBk
                        , gbsProbes = nProbes
                        , gbsDeviceMs = ms
                        , gbsE2EMs = ms
                        , gbsSupersteps = maxUsed
                        , gbsInteractions = totUsed
                        }
            pure (GpuBatchPassed stats)
        | otherwise =
            case evalFProgProbeCPU perProbeFuel defMap (fromIntegral idx) of
                Nothing -> do
                    tEnd <- getMonotonicTimeNSec
                    let ms = fromIntegral (tEnd - tStart) * 1.0e-6
                        stats =
                            GpuBatchStats
                                { gbsBackend = resolvedBk
                                , gbsProbes = idx + 1
                                , gbsDeviceMs = ms
                                , gbsE2EMs = ms
                                , gbsSupersteps = perProbeFuel
                                , gbsInteractions = totUsed + perProbeFuel
                                }
                    pure
                        ( GpuBatchInconclusive
                            "probe exceeded CPU step budget without reducing to a scalar verdict"
                            stats
                        )
                Just (0, used) ->
                    runCpuLoop tStart defMap nProbes perProbeFuel resolvedBk (idx + 1) (max maxUsed used) (totUsed + used)
                Just (_, used) -> do
                    tEnd <- getMonotonicTimeNSec
                    let ms = fromIntegral (tEnd - tStart) * 1.0e-6
                        stats =
                            GpuBatchStats
                                { gbsBackend = resolvedBk
                                , gbsProbes = idx + 1
                                , gbsDeviceMs = ms
                                , gbsE2EMs = ms
                                , gbsSupersteps = max maxUsed used
                                , gbsInteractions = totUsed + used
                                }
                        decoded = decodeProbeInputs (gbcSeed cfg) (gbcMaxSize cfg) nProbes kinds idx
                    pure (GpuBatchCounterexample idx decoded stats)

-- | Convenience wrapper that opens a temporary session for one batch run.
runGpuEqualityBatchOnce ::
    GpuBatchConfig ->
    [GpuValKind] ->
    FProg ->
    IO GpuBatchOutcome
runGpuEqualityBatchOnce cfg kinds prog =
    withGpuBatchSession (gbcBackend cfg) $ \sess ->
        runGpuEqualityBatch sess cfg kinds prog

--------------------------------------------------------------------------------
-- GHC Core and SourceTable Translation
--------------------------------------------------------------------------------

-- | Metadata for one quantified goal parameter translated to GPU probes.
data CoreParamInfo = CoreParamInfo
    { cpiOrigVar :: !Var
    -- ^ Original source binder from the Dependent Haskell type.
    , cpiParamId :: !Id
    -- ^ Reified Core parameter 'Id' appearing free in @lhsCore@ and @rhsCore@.
    , cpiDomTy :: !Type
    -- ^ Monomorphic domain 'Type' of the parameter.
    , cpiKind :: !GpuValKind
    -- ^ Classified GPU value kind.
    , cpiNatCons :: !(Maybe (DataCon, DataCon))
    -- ^ For 'GpuNat', @(zeroDataCon, succDataCon)@ used to materialize counterexamples.
    }

-- | Result of translating an equality goal into a batched GPU equality 'FProg'.
data CompiledGpuGoal = CompiledGpuGoal
    { cggParams :: ![CoreParamInfo]
    -- ^ Quantified parameters in argument order.
    , cggResultKind :: !GpuValKind
    -- ^ Result kind of @lhs@ and @rhs@.
    , cggExactBitSemantics :: !Bool
    {- ^ 'True' when every boundary and arithmetic operation is bit-exact with
    Haskell (no 64-bit vs 32-bit signed @Int@ truncation ambiguity).
    -}
    , cggProg :: !FProg
    -- ^ Closed @k@-argument predicate returning @0@ on equal and nonzero on mismatch.
    }

{- | Classify a monomorphic GHC 'Type' into a supported 'GpuValKind', returning
@(zeroDataCon, succDataCon)@ for any Peano natural datatype.
-}
classifyGpuValKind :: Type -> Maybe (GpuValKind, Maybe (DataCon, DataCon))
classifyGpuValKind ty =
    case splitTyConApp_maybe (coreFullView ty) of
        Just (tc, [])
            | occ == "Word32" -> Just (GpuWord32, Nothing)
            | occ == "Int" -> Just (GpuInt, Nothing)
            | occ == "Bool" -> Just (GpuBool, Nothing)
            | isVanillaAlgTyCon tc
            , isBoxedDataTyCon tc
            , [dc1, dc2] <- tyConDataCons tc
            , isVanillaDataCon dc1
            , isVanillaDataCon dc2 ->
                matchPeano tc dc1 dc2
          where
            occ = occNameString (getOccName tc)
        _ -> Nothing
  where
    matchPeano tc dc1 dc2
        | dataConSourceArity dc1 == 0
        , dataConSourceArity dc2 == 1
        , [fTy] <- map scaledThing (dataConInstArgTys dc2 [])
        , Just (fTc, []) <- splitTyConApp_maybe (coreFullView fTy)
        , fTc == tc =
            Just (GpuNat True, Just (dc1, dc2))
        | dataConSourceArity dc2 == 0
        , dataConSourceArity dc1 == 1
        , [fTy] <- map scaledThing (dataConInstArgTys dc1 [])
        , Just (fTc, []) <- splitTyConApp_maybe (coreFullView fTy)
        , fTc == tc =
            Just (GpuNat False, Just (dc2, dc1))
        | otherwise = Nothing

coContainsUnivCo :: Coercion -> Bool
coContainsUnivCo = \case
    UnivCo{} -> True
    Refl _ -> False
    GRefl _ _ mc -> mcoHas mc
    TyConAppCo _ _ cs -> any coContainsUnivCo cs
    AppCo c1 c2 -> coContainsUnivCo c1 || coContainsUnivCo c2
    TermAppCo _ c -> coContainsUnivCo c
    DepFunCo _ _ _ mc c -> mcoHas mc || coContainsUnivCo c
    ForAllCo _ _ _ c1 mc c2 -> coContainsUnivCo c1 || mcoHas mc || coContainsUnivCo c2
    FunCo _ _ _ c1 c2 c3 c4 ->
        coContainsUnivCo c1 || coContainsUnivCo c2 || coContainsUnivCo c3 || coContainsUnivCo c4
    CoVarCo _ -> False
    HoleCo _ -> False
    AxiomCo _ cs -> any coContainsUnivCo cs
    SymCo c -> coContainsUnivCo c
    TransCo c1 c2 -> coContainsUnivCo c1 || coContainsUnivCo c2
    SelCo _ c -> coContainsUnivCo c
    LRCo _ c -> coContainsUnivCo c
    InstCo c1 c2 -> coContainsUnivCo c1 || coContainsUnivCo c2
    KindCo c -> coContainsUnivCo c
    SubCo c -> coContainsUnivCo c
  where
    mcoHas MRefl = False
    mcoHas (MCo c) = coContainsUnivCo c

forbiddenOccNames :: Set.Set String
forbiddenOccNames =
    Set.fromList
        [ "error"
        , "errorWithoutStackTrace"
        , "undefined"
        , "patError"
        , "irrefutPatError"
        , "recSelError"
        , "recConError"
        , "recUpdError"
        , "absentError"
        , "noMethodBindingError"
        , "nonExhaustiveGuardsError"
        , "typeError"
        , "divZeroError"
        , "overflowError"
        , "underflowError"
        , "ratioZeroDenomError"
        , "throw"
        , "throwIO"
        , "raise#"
        , "raiseIO#"
        , "runRW#"
        , "unsafePerformIO"
        , "unsafeDupablePerformIO"
        , "unsafeInterleaveIO"
        , "unsafeCoerce"
        , "unsafeCoerce#"
        , "trace"
        , "traceShow"
        ]

forbiddenTyConNames :: Set.Set String
forbiddenTyConNames =
    Set.fromList
        [ "IO"
        , "State#"
        , "RealWorld"
        , "Float"
        , "Float#"
        , "Double"
        , "Double#"
        , "Addr#"
        , "ByteArray#"
        , "MutableByteArray#"
        , "MVar"
        , "IORef"
        , "ST"
        , "Integer"
        , "Natural"
        ]

checkTypeSupported :: Type -> Either String ()
checkTypeSupported = go
  where
    go (TyConApp tc args) = do
        let nm = occNameString (getOccName tc)
        when (Set.member nm forbiddenTyConNames) $
            Left ("unsupported or effectful type in GPU batch falsifier: " ++ nm)
        mapM_ go args
    go (AppTy a b) = go a >> go b
    go (FunTy _ _ _ a b) = go a >> go b
    go (ForAllTy _ _ b) = go b
    go (CastTy t co) = do
        when (coContainsUnivCo co) $
            Left "unsafe UnivCo found in type cast"
        go t
    go _ = Right ()

checkIdSafe :: Id -> Either String ()
checkIdSafe v = do
    let occ = occNameString (getOccName v)
    when (Set.member occ forbiddenOccNames) $
        Left ("partial or impure operation rejected in GPU batch mode: " ++ occ)
    case totalityInfo (idInfo v) of
        TotalityFun (VerdictNotTotal _ _) ->
            Left ("non-total binding rejected in GPU batch mode: " ++ occ)
        _ -> Right ()

uKey :: (Uniquable a) => a -> Word64
uKey = getKey . getUnique

data TransState = TransState
    { tsFresh :: !Int
    , tsDefs :: ![(String, FExpr)]
    , tsVisitedIds :: !(Map.Map Word64 String)
    , tsVisitedFams :: !(Map.Map Word64 String)
    , tsUsedInt :: !Bool
    }

type TransM a = TransState -> Either String (a, TransState)

pureT :: a -> TransM a
pureT x st = Right (x, st)

failT :: String -> TransM a
failT errMsg _ = Left errMsg

bindT :: TransM a -> (a -> TransM b) -> TransM b
bindT m k st = case m st of
    Left err -> Left err
    Right (a, st1) -> k a st1

fmapT :: (a -> b) -> TransM a -> TransM b
fmapT f m st = case m st of
    Left err -> Left err
    Right (a, st1) -> Right (f a, st1)

mapMT :: (a -> TransM b) -> [a] -> TransM [b]
mapMT _ [] = pureT []
mapMT f (x : xs) =
    bindT (f x) $ \y ->
        bindT (mapMT f xs) $ \ys ->
            pureT (y : ys)

freshIdent :: String -> TransM String
freshIdent pfx st =
    let i = tsFresh st
     in Right (pfx ++ "_" ++ show i, st{tsFresh = i + 1})

addDefT :: String -> FExpr -> TransM ()
addDefT nm rhs st = Right ((), st{tsDefs = tsDefs st ++ [(nm, rhs)]})

markUsedIntT :: TransM ()
markUsedIntT st = Right ((), st{tsUsedInt = True})

idVarName :: Id -> String
idVarName v =
    let raw = occNameString (getOccName v)
        clean = [c | c <- raw, c /= ' ' && c /= '(' && c /= ')' && c /= '\n' && c /= ':']
        base = if null clean then "v" else clean
     in base ++ "_" ++ show (uKey v)

data TransCtx = TransCtx
    { tcLocalDefs :: !(NameEnv (Id, CoreExpr))
    , tcLocalVars :: !(Map.Map Word64 FExpr)
    }

stripTicks :: CoreExpr -> CoreExpr
stripTicks (Tick _ e) = stripTicks e
stripTicks e = e

isDictTy :: Type -> Bool
isDictTy ty =
    case splitTyConApp_maybe ty of
        Just (tc, _) -> isClassTyCon tc
        Nothing -> False

isDictArg :: CoreExpr -> Bool
isDictArg (Var v) = isDictId v || ("$" `isPrefixOf` occNameString (getOccName v) && isDictTy (idType v))
isDictArg e = isDictTy (exprType e)

stripNonValArgs :: [CoreExpr] -> [CoreExpr]
stripNonValArgs = filter (\a -> not (isTypeArg a) && not (isCoArg a) && not (isDictArg a))

firstTyArg :: [CoreExpr] -> Maybe Type
firstTyArg [] = Nothing
firstTyArg (Type t : _) = Just t
firstTyArg (_ : rest) = firstTyArg rest

isIntType :: Type -> Bool
isIntType ty =
    case splitTyConApp_maybe (coreFullView ty) of
        Just (tc, []) -> occNameString (getOccName tc) `elem` ["Int", "Int#"]
        _ -> False

isWord32Type :: Type -> Bool
isWord32Type ty =
    case splitTyConApp_maybe (coreFullView ty) of
        Just (tc, []) -> occNameString (getOccName tc) `elem` ["Word32", "Word32#"]
        _ -> False

isNumericSupportedType :: Type -> Bool
isNumericSupportedType ty = isIntType ty || isWord32Type ty

matchLitWord32 :: CoreExpr -> Maybe (Word32, Bool)
matchLitWord32 e0 = case stripTicks e0 of
    Lit (LitNumber nt n) ->
        let isSigned = case nt of
                LitNumInt -> True
                LitNumInt64 -> True
                LitNumInt32 -> True
                LitNumBigNat -> False
                _ -> False
         in Just (fromIntegral n, isSigned)
    App f a -> case stripTicks f of
        Var v -> case occNameString (getOccName v) of
            "IS" -> fmap (\(w, _) -> (w, True)) (matchLitWord32 a)
            "I#" -> fmap (\(w, _) -> (w, True)) (matchLitWord32 a)
            "W32#" -> fmap (\(w, _) -> (w, False)) (matchLitWord32 a)
            "W#" -> fmap (\(w, _) -> (w, False)) (matchLitWord32 a)
            "wordToWord32#" -> fmap (\(w, _) -> (w, False)) (matchLitWord32 a)
            "intToWord32#" -> fmap (\(w, _) -> (w, False)) (matchLitWord32 a)
            "int2Word#" -> matchLitWord32 a
            "word2Int#" -> matchLitWord32 a
            _ -> matchFromInt (collectArgs (App f a))
        _ -> matchFromInt (collectArgs (App f a))
    _ -> Nothing
  where
    matchFromInt (Var hd, args) =
        let occ = occNameString (getOccName hd)
            vargs = stripNonValArgs args
            mbTy = firstTyArg args
            tyOk = maybe True isNumericSupportedType mbTy
         in if not tyOk
                then Nothing
                else case (occ, vargs) of
                    ("fromInteger", [x]) ->
                        fmap (\(w, _) -> (w, maybe False isIntType mbTy)) (matchLitWord32 x)
                    ("fromIntegral", [x]) ->
                        fmap (\(w, _) -> (w, maybe False isIntType mbTy)) (matchLitWord32 x)
                    ("negate", [x]) ->
                        fmap (\(w, s) -> (negate w, s)) (matchLitWord32 x)
                    _ -> Nothing
    matchFromInt _ = Nothing

signedLtF :: FExpr -> FExpr -> FExpr
signedLtF a b =
    FOp2 FLt (FOp2 FXor a (FNum 0x80000000)) (FOp2 FXor b (FNum 0x80000000))

peepholeBoolCond :: FExpr -> Maybe FExpr
peepholeBoolCond (FIf c t f)
    | t == scottTrue && f == scottFalse = Just c
peepholeBoolCond _ = Nothing

boolFromCond :: FExpr -> FExpr
boolFromCond c = FIf c scottTrue scottFalse

negBoolFromCond :: FExpr -> FExpr
negBoolFromCond c = FIf c scottFalse scottTrue

-- | Emit a pure Scott-encoded constructor application for any vanilla boxed ADT.
emitScottDataCon :: DataCon -> [FExpr] -> TransM FExpr
emitScottDataCon dc argExprs = do
    let tc = dataConTyCon dc
        dcs = tyConDataCons tc
        k = length dcs
        conIdx = dataConTag dc - 1
        arity = dataConSourceArity dc
        remArity = arity - length argExprs
    if remArity < 0 || conIdx < 0 || conIdx >= k
        then failT ("unexpected DataCon arity/tag: " ++ occNameString (getOccName dc))
        else bindT (mapMT (\i -> freshIdent ("ca" ++ show i)) [0 .. remArity - 1]) $ \etaNames ->
            bindT (mapMT (\i -> freshIdent ("cb" ++ show i)) [0 .. k - 1]) $ \brNames ->
                case drop conIdx brNames of
                    chosenBr : _ ->
                        let allArgs = argExprs ++ map FVar etaNames
                            body = foldl' FApp (FVar chosenBr) allArgs
                            scottTerm = foldr FLam body brNames
                         in pureT (foldr FLam scottTerm etaNames)
                    [] -> failT "DataCon index out of bounds"

isTransparentNumericCon :: String -> Bool
isTransparentNumericCon occ = occ `elem` ["W32#", "I#", "W#", "IS"]

tryKnownHead :: TransCtx -> Id -> [CoreExpr] -> Maybe (TransM FExpr)
tryKnownHead ctx v rawArgs =
    let occ = occNameString (getOccName v)
        valArgs = stripNonValArgs rawArgs
        mbTy = firstTyArg rawArgs
        argIsInt = maybe (isIntType (exprType (Var v))) isIntType mbTy
        argIsNumOk = maybe True isNumericSupportedType mbTy
        binOp isSigned op = case valArgs of
            [a, b] -> Just $
                bindT (if isSigned then markUsedIntT else pureT ()) $ \_ ->
                    bindT (transExpr ctx a) $ \a' ->
                        bindT (transExpr ctx b) $ \b' ->
                            pureT (FOp2 op a' b')
            _ -> Nothing
        cmpRaw isSigned mk = case valArgs of
            [a, b] -> Just $
                bindT (if isSigned then markUsedIntT else pureT ()) $ \_ ->
                    bindT (transExpr ctx a) $ \a' ->
                        bindT (transExpr ctx b) $ \b' ->
                            pureT (mk a' b')
            _ -> Nothing
        boxedBinOp op
            | not argIsNumOk = Nothing
            | otherwise = binOp argIsInt op
        boxedCmp mk
            | not argIsNumOk = Nothing
            | otherwise = cmpRaw argIsInt mk
     in case isDataConWorkId_maybe v of
            Just dc
                | isTransparentNumericCon occ -> unaryTransparent (occ == "I#" || occ == "IS") valArgs
                | occ == "(,)" -> case valArgs of
                    [a, b] -> Just $
                        bindT (transExpr ctx a) $ \a' ->
                            bindT (transExpr ctx b) $ \b' ->
                                pureT (FPair a' b')
                    [] -> Just (pureT (FLam "$p1" (FLam "$p2" (FPair (FVar "$p1") (FVar "$p2")))))
                    _ -> Nothing
                | isVanillaAlgTyCon (dataConTyCon dc)
                , isBoxedDataTyCon (dataConTyCon dc)
                , isVanillaDataCon dc ->
                    Just $
                        bindT (mapMT (transExpr ctx) valArgs) $ \argsF ->
                            emitScottDataCon dc argsF
                | otherwise -> Nothing
            Nothing -> case isDataConWrapId_maybe v of
                Just dc
                    | isTransparentNumericCon occ -> unaryTransparent (occ == "I#" || occ == "IS") valArgs
                    | occ == "(,)" -> case valArgs of
                        [a, b] -> Just $
                            bindT (transExpr ctx a) $ \a' ->
                                bindT (transExpr ctx b) $ \b' ->
                                    pureT (FPair a' b')
                        [] -> Just (pureT (FLam "$p1" (FLam "$p2" (FPair (FVar "$p1") (FVar "$p2")))))
                        _ -> Nothing
                    | isVanillaAlgTyCon (dataConTyCon dc)
                    , isBoxedDataTyCon (dataConTyCon dc)
                    , isVanillaDataCon dc ->
                        Just $
                            bindT (mapMT (transExpr ctx) valArgs) $ \argsF ->
                                emitScottDataCon dc argsF
                    | otherwise -> Nothing
                Nothing -> case occ of
                    "wordToWord32#" -> unaryTransparent False valArgs
                    "word32ToWord#" -> unaryTransparent False valArgs
                    "intToWord32#" -> unaryTransparent True valArgs
                    "word32ToInt#" -> unaryTransparent True valArgs
                    "int2Word#" -> unaryTransparent True valArgs
                    "word2Int#" -> unaryTransparent True valArgs
                    "fromInteger" | argIsNumOk -> unaryTransparent argIsInt valArgs
                    "fromIntegral" | argIsNumOk -> unaryTransparent argIsInt valArgs
                    "id" -> unaryTransparent False valArgs
                    "$" -> case valArgs of
                        [f, a] -> Just $
                            bindT (transExpr ctx f) $ \f' ->
                                bindT (transExpr ctx a) $ \a' ->
                                    pureT (FApp f' a')
                        _ -> Nothing
                    "." -> case valArgs of
                        [f, g] -> Just $
                            bindT (transExpr ctx f) $ \f' ->
                                bindT (transExpr ctx g) $ \g' ->
                                    bindT (freshIdent "comp") $ \x ->
                                        pureT (FLam x (FApp f' (FApp g' (FVar x))))
                        [f, g, x] -> Just $
                            bindT (transExpr ctx f) $ \f' ->
                                bindT (transExpr ctx g) $ \g' ->
                                    bindT (transExpr ctx x) $ \x' ->
                                        pureT (FApp f' (FApp g' x'))
                        _ -> Nothing
                    -- Unboxed Word32# / Word# arithmetic and comparisons (unsigned)
                    "plusWord32#" -> binOp False FAdd
                    "plusWord#" -> binOp False FAdd
                    "subWord32#" -> binOp False FSub
                    "minusWord#" -> binOp False FSub
                    "timesWord32#" -> binOp False FMul
                    "timesWord#" -> binOp False FMul
                    "xorWord32#" -> binOp False FXor
                    "xor#" -> binOp False FXor
                    "andWord32#" -> binOp False FAnd
                    "and#" -> binOp False FAnd
                    "orWord32#" -> binOp False FOr
                    "or#" -> binOp False FOr
                    "uncheckedShiftRLWord32#" -> binOp False FShr
                    "uncheckedShiftLWord32#" -> binOp False FShl
                    "ltWord32#" -> binOp False FLt
                    "ltWord#" -> binOp False FLt
                    "gtWord32#" -> cmpRaw False (\a b -> FOp2 FLt b a)
                    "gtWord#" -> cmpRaw False (\a b -> FOp2 FLt b a)
                    "leWord32#" -> cmpRaw False (\a b -> FOp2 FXor (FNum 1) (FOp2 FLt b a))
                    "leWord#" -> cmpRaw False (\a b -> FOp2 FXor (FNum 1) (FOp2 FLt b a))
                    "geWord32#" -> cmpRaw False (\a b -> FOp2 FXor (FNum 1) (FOp2 FLt a b))
                    "geWord#" -> cmpRaw False (\a b -> FOp2 FXor (FNum 1) (FOp2 FLt a b))
                    "eqWord32#" -> binOp False FEq
                    "eqWord#" -> binOp False FEq
                    "neWord32#" -> cmpRaw False (\a b -> FOp2 FXor (FNum 1) (FOp2 FEq a b))
                    "neWord#" -> cmpRaw False (\a b -> FOp2 FXor (FNum 1) (FOp2 FEq a b))
                    -- Unboxed Int# arithmetic and signed comparisons
                    "+#" -> binOp True FAdd
                    "-#" -> binOp True FSub
                    "*#" -> binOp True FMul
                    "negateInt#" -> case valArgs of
                        [a] -> Just $
                            bindT markUsedIntT $ \_ ->
                                bindT (transExpr ctx a) $ \a' ->
                                    pureT (FOp2 FSub (FNum 0) a')
                        _ -> Nothing
                    "xorI#" -> binOp True FXor
                    "andI#" -> binOp True FAnd
                    "orI#" -> binOp True FOr
                    "uncheckedIShiftRL#" -> binOp True FShr
                    "uncheckedIShiftL#" -> binOp True FShl
                    "==#" -> binOp True FEq
                    "/=#" -> cmpRaw True (\a b -> FOp2 FXor (FNum 1) (FOp2 FEq a b))
                    "<#" -> cmpRaw True signedLtF
                    ">#" -> cmpRaw True (\a b -> signedLtF b a)
                    "<=#" -> cmpRaw True (\a b -> FOp2 FXor (FNum 1) (signedLtF b a))
                    ">=#" -> cmpRaw True (\a b -> FOp2 FXor (FNum 1) (signedLtF a b))
                    "isTrue#" -> case valArgs of
                        [c] -> Just (fmapT boolFromCond (transExpr ctx c))
                        _ -> Nothing
                    -- Boxed Num / Bits / Eq / Ord methods (guarded by type check)
                    "+" -> boxedBinOp FAdd
                    "-" -> boxedBinOp FSub
                    "*" -> boxedBinOp FMul
                    "negate" | argIsNumOk -> case valArgs of
                        [a] -> Just $
                            bindT (if argIsInt then markUsedIntT else pureT ()) $ \_ ->
                                bindT (transExpr ctx a) $ \a' ->
                                    pureT (FOp2 FSub (FNum 0) a')
                        _ -> Nothing
                    "xor" -> boxedBinOp FXor
                    ".&." -> boxedBinOp FAnd
                    ".|." -> boxedBinOp FOr
                    "shiftR" -> boxedBinOp FShr
                    "shiftL" -> boxedBinOp FShl
                    "min"
                        | argIsNumOk && not argIsInt -> boxedBinOp FMin
                        | argIsNumOk && argIsInt -> case valArgs of
                            [a, b] -> Just $
                                bindT markUsedIntT $ \_ ->
                                    bindT (transExpr ctx a) $ \a' ->
                                        bindT (transExpr ctx b) $ \b' ->
                                            bindT (freshIdent "mna") $ \va ->
                                                bindT (freshIdent "mnb") $ \vb ->
                                                    pureT
                                                        ( FLet va a'
                                                            $ FLet vb b'
                                                            $ FIf (signedLtF (FVar va) (FVar vb)) (FVar va) (FVar vb)
                                                        )
                            _ -> Nothing
                    "max"
                        | argIsNumOk && not argIsInt -> boxedBinOp FMax
                        | argIsNumOk && argIsInt -> case valArgs of
                            [a, b] -> Just $
                                bindT markUsedIntT $ \_ ->
                                    bindT (transExpr ctx a) $ \a' ->
                                        bindT (transExpr ctx b) $ \b' ->
                                            bindT (freshIdent "mxa") $ \va ->
                                                bindT (freshIdent "mxb") $ \vb ->
                                                    pureT
                                                        ( FLet va a'
                                                            $ FLet vb b'
                                                            $ FIf (signedLtF (FVar va) (FVar vb)) (FVar vb) (FVar va)
                                                        )
                            _ -> Nothing
                    "=="
                        | argIsNumOk -> boxedCmp (\a b -> boolFromCond (FOp2 FEq a b))
                        | Just t <- mbTy
                        , Just (GpuBool, _) <- classifyGpuValKind t -> case valArgs of
                            [a, b] -> Just $
                                bindT (transExpr ctx a) $ \a' ->
                                    bindT (transExpr ctx b) $ \b' ->
                                        let ob x = FApp (FApp x (FNum 0)) (FNum 1)
                                         in pureT (boolFromCond (FOp2 FEq (ob a') (ob b')))
                            _ -> Nothing
                        | Just t <- mbTy
                        , Just (GpuNat z0, _) <- classifyGpuValKind t -> case valArgs of
                            [a, b] -> Just $
                                bindT (transExpr ctx a) $ \a' ->
                                    bindT (transExpr ctx b) $ \b' ->
                                        let def@(refNm, _) = eqNatDef z0
                                         in bindT (addDefT refNm (snd def)) $ \_ ->
                                                pureT (negBoolFromCond (FApp (FApp (FRef refNm) a') b'))
                            _ -> Nothing
                    "/="
                        | argIsNumOk -> boxedCmp (\a b -> negBoolFromCond (FOp2 FEq a b))
                        | Just t <- mbTy
                        , Just (GpuBool, _) <- classifyGpuValKind t -> case valArgs of
                            [a, b] -> Just $
                                bindT (transExpr ctx a) $ \a' ->
                                    bindT (transExpr ctx b) $ \b' ->
                                        let ob x = FApp (FApp x (FNum 0)) (FNum 1)
                                         in pureT (negBoolFromCond (FOp2 FEq (ob a') (ob b')))
                            _ -> Nothing
                    "<" ->
                        boxedCmp (\a b -> boolFromCond (if argIsInt then signedLtF a b else FOp2 FLt a b))
                    ">" ->
                        boxedCmp (\a b -> boolFromCond (if argIsInt then signedLtF b a else FOp2 FLt b a))
                    "<=" ->
                        boxedCmp (\a b -> negBoolFromCond (if argIsInt then signedLtF b a else FOp2 FLt b a))
                    ">=" ->
                        boxedCmp (\a b -> negBoolFromCond (if argIsInt then signedLtF a b else FOp2 FLt a b))
                    -- Pure Scott Bool operations
                    "not" -> case valArgs of
                        [b] -> Just $
                            bindT (transExpr ctx b) $ \b' ->
                                pureT (FApp (FApp b' scottTrue) scottFalse)
                        _ -> Nothing
                    "&&" -> case valArgs of
                        [a, b] -> Just $
                            bindT (transExpr ctx a) $ \a' ->
                                bindT (transExpr ctx b) $ \b' ->
                                    pureT (FApp (FApp a' scottFalse) b')
                        _ -> Nothing
                    "||" -> case valArgs of
                        [a, b] -> Just $
                            bindT (transExpr ctx a) $ \a' ->
                                bindT (transExpr ctx b) $ \b' ->
                                    pureT (FApp (FApp a' b') scottTrue)
                        _ -> Nothing
                    -- Native CON pair projections
                    "fst" -> case valArgs of
                        [p] -> Just $
                            bindT (transExpr ctx p) $ \p' ->
                                bindT (freshIdent "pa") $ \pa ->
                                    bindT (freshIdent "pb") $ \pb ->
                                        pureT (FLetPair pa pb p' (FVar pa))
                        _ -> Nothing
                    "snd" -> case valArgs of
                        [p] -> Just $
                            bindT (transExpr ctx p) $ \p' ->
                                bindT (freshIdent "pa") $ \pa ->
                                    bindT (freshIdent "pb") $ \pb ->
                                        pureT (FLetPair pa pb p' (FVar pb))
                        _ -> Nothing
                    _ -> Nothing
  where
    unaryTransparent isSigned [x] = Just $
        bindT (if isSigned then markUsedIntT else pureT ()) $ \_ ->
            transExpr ctx x
    unaryTransparent _ _ = Nothing

transVar :: TransCtx -> Id -> TransM FExpr
transVar ctx v =
    case checkIdSafe v of
        Left err -> failT err
        Right () -> case checkTypeSupported (idType v) of
            Left err -> failT err
            Right () ->
                case Map.lookup (uKey v) (tcLocalVars ctx) of
                    Just expr -> pureT expr
                    Nothing ->
                        case tryKnownHead ctx v [] of
                            Just m -> m
                            Nothing -> transGlobalOrTopDef ctx v

idSourceTableTyCon :: Id -> Maybe TyCon
idSourceTableTyCon v =
    case idDetails v of
        SourceTableId _ tc _ -> Just tc
        CheckedClosureSourceTableId _ tc _ -> Just tc
        RecSelId{sel_sourceTable = mbTc} -> mbTc
        _ -> Nothing

transGlobalOrTopDef :: TransCtx -> Id -> TransM FExpr
transGlobalOrTopDef ctx v st0 =
    let u = uKey v
     in case Map.lookup u (tsVisitedIds st0) of
            Just defName -> Right (FRef defName, st0)
            Nothing ->
                case lookupNameEnv (tcLocalDefs ctx) (idName v) of
                    Just (_, rhs) ->
                        compileIdRhs u v rhs st0
                    Nothing ->
                        case maybeUnfoldingTemplate (realIdUnfolding v) of
                            Just rhs ->
                                case compileIdRhs u v rhs st0 of
                                    Right res -> Right res
                                    Left err ->
                                        -- Unfolding may call a private helper without an unfolding
                                        -- (e.g. accPlus -> accPlus_go); try certified SourceTable next.
                                        case idSourceTableTyCon v of
                                            Just famTc -> transFamTyCon ctx famTc st0
                                            Nothing -> Left err
                            Nothing ->
                                case idSourceTableTyCon v of
                                    Just famTc -> transFamTyCon ctx famTc st0
                                    Nothing ->
                                        Left
                                            ( "no inspectable Core unfolding or SourceTable for binding: "
                                                ++ occNameString (getOccName v)
                                            )
  where
    compileIdRhs u fnId rhs s0 =
        let defName = "def_" ++ idVarName fnId
            s1 = s0{tsVisitedIds = Map.insert u defName (tsVisitedIds s0)}
            topCtx = ctx{tcLocalVars = Map.empty}
         in case transExpr topCtx rhs s1 of
                Left err -> Left err
                Right (rhsF, s2) ->
                    let s3 = s2{tsDefs = tsDefs s2 ++ [(defName, rhsF)]}
                     in Right (FRef defName, s3)

--------------------------------------------------------------------------------
-- Closed Type-Family SourceTable Compiler (Imported Structural Definitions)
--------------------------------------------------------------------------------

{- | Translate a certified closed type-family 'TyCon' (@T:plus@, @T:accPlus@,
etc.) into a closed top-level 'FRef' definition via pattern-matrix compilation.
-}
transFamTyCon :: TransCtx -> TyCon -> TransM FExpr
transFamTyCon ctx tc st0 =
    let u = uKey tc
     in case Map.lookup u (tsVisitedFams st0) of
            Just defName -> Right (FRef defName, st0)
            Nothing ->
                case famTyConFlav_maybe tc of
                    Just (ClosedTypeFamilyTyCon ctf)
                        | Just ax <- closedTyFamCoAxiom_maybe ctf ->
                            let brs = fromBranches (coAxiomBranches ax)
                             in case brs of
                                    [] -> Left ("empty SourceTable family: " ++ occNameString (getOccName tc))
                                    b0 : _ -> do
                                        when (any (not . null . coAxBranchCoVars) brs) $
                                            Left ("SourceTable with coercion vars unsupported: " ++ occNameString (getOccName tc))
                                        let allVis = map (filterOutInvisibleTypes tc . coAxBranchLHS) brs
                                            arity = length (filterOutInvisibleTypes tc (coAxBranchLHS b0))
                                        when (any (\ps -> length ps /= arity) allVis) $
                                            Left ("inconsistent SourceTable branch arity: " ++ occNameString (getOccName tc))
                                        let defName = "fam_" ++ cleanOcc (occNameString (getOccName tc)) ++ "_" ++ show u
                                            st1 = st0{tsVisitedFams = Map.insert u defName (tsVisitedFams st0)}
                                            argNames = ["$fa" ++ show i | i <- [0 .. arity - 1]]
                                            matrix = zipWith (\ps br -> (ps, coAxBranchRHS br)) allVis brs
                                        (bodyF, st2) <- compileFamMatrix ctx argNames Map.empty matrix st1
                                        let fnF = foldr FLam bodyF argNames
                                            st3 = st2{tsDefs = tsDefs st2 ++ [(defName, fnF)]}
                                        Right (FRef defName, st3)
                    _ -> Left ("TyCon is not a closed SourceTable family: " ++ occNameString (getOccName tc))
  where
    cleanOcc s = [c | c <- s, c /= ':' && c /= ' ' && c /= '(' && c /= ')']

-- | Compile a closed type-family pattern matrix into nested Scott eliminators.
compileFamMatrix ::
    TransCtx ->
    [String] ->
    Map.Map Word64 FExpr ->
    [([Type], Type)] ->
    TransM FExpr
compileFamMatrix _ _ _ [] = failT "non-exhaustive SourceTable pattern matrix"
compileFamMatrix ctx colVars env ((pats0, rhs0) : restRows) =
    case findConColumn 0 pats0 of
        Nothing ->
            let env' = foldl' bindPatVar env (zip pats0 colVars)
             in transFamRhsType ctx env' rhs0
        Just (colIdx, scrutTc) ->
            if not (isVanillaAlgTyCon scrutTc && isBoxedDataTyCon scrutTc)
                then failT ("unsupported SourceTable pattern TyCon: " ++ occNameString (getOccName scrutTc))
                else
                    let dcs = tyConDataCons scrutTc
                     in if null dcs || not (all isVanillaDataCon dcs)
                            then failT ("non-vanilla SourceTable pattern TyCon: " ++ occNameString (getOccName scrutTc))
                            else case splitAt colIdx colVars of
                                (preCols, scrutVar : postCols) ->
                                    -- Push trailing columns inside each branch lambda so they are not
                                    -- duplicated by DUP nodes across constructor branches in recursive calls.
                                    bindT
                                        ( mapMT
                                            (compileConBranch preCols postCols colIdx ((pats0, rhs0) : restRows))
                                            dcs
                                        )
                                        $ \brExprs ->
                                            pureT (foldl' FApp (foldl' FApp (FVar scrutVar) brExprs) (map FVar postCols))
                                _ -> failT "SourceTable pattern column out of bounds"
  where
    bindPatVar m (pTy, vNm) =
        case coreFullView pTy of
            TyVarTy tv -> Map.insert (uKey tv) (FVar vNm) m
            TermVarTy tv -> Map.insert (uKey tv) (FVar vNm) m
            _ -> m

    findConColumn _ [] = Nothing
    findConColumn !idx (p : ps) =
        case splitTyConApp_maybe (coreFullView p) of
            Just (tc, _)
                | Just dc <- isPromotedDataCon_maybe tc -> Just (idx, dataConTyCon dc)
            _ -> findConColumn (idx + 1) ps

    compileConBranch preCols postCols colIdx rows dc =
        let arity = dataConSourceArity dc
         in bindT (mapMT (\i -> freshIdent ("fp" ++ show i)) [0 .. arity - 1]) $ \fieldVars ->
                bindT (mapMT (\i -> freshIdent ("ft" ++ show i)) [0 .. length postCols - 1]) $ \postVars ->
                    let subRows = specializeRows colIdx dc arity rows
                     in if null subRows
                            then failT ("missing SourceTable branch for constructor: " ++ occNameString (getOccName dc))
                            else
                                let colVars' = preCols ++ fieldVars ++ postVars
                                 in fmapT (\body -> foldr FLam (foldr FLam body postVars) fieldVars) (compileFamMatrix ctx colVars' env subRows)

    specializeRows :: Int -> DataCon -> Int -> [([Type], Type)] -> [([Type], Type)]
    specializeRows colIdx dc arity = foldr step []
      where
        step (ps, rhs) acc =
            case splitAt colIdx ps of
                (pre, p : post) ->
                    case coreFullView p of
                        TyVarTy _ ->
                            let wilds = replicate arity (mkTyConApp unitTyCon [])
                             in (pre ++ wilds ++ post, rhs) : acc
                        TermVarTy _ ->
                            let wilds = replicate arity (mkTyConApp unitTyCon [])
                             in (pre ++ wilds ++ post, rhs) : acc
                        _ ->
                            case splitTyConApp_maybe (coreFullView p) of
                                Just (pTc, pArgs)
                                    | Just pDc <- isPromotedDataCon_maybe pTc
                                    , pDc == dc ->
                                        let visArgs = filterOutInvisibleTypes pTc pArgs
                                         in if length visArgs == arity
                                                then (pre ++ visArgs ++ post, rhs) : acc
                                                else acc
                                _ -> acc
                _ -> acc

transFamRhsType :: TransCtx -> Map.Map Word64 FExpr -> Type -> TransM FExpr
transFamRhsType ctx env ty0 =
    case coreFullView ty0 of
        CastTy inner co ->
            if coContainsUnivCo co
                then failT "unsafe UnivCo in SourceTable RHS"
                else transFamRhsType ctx env inner
        TyVarTy tv ->
            case Map.lookup (uKey tv) env of
                Just e -> pureT e
                Nothing -> failT ("unbound type variable in SourceTable RHS: " ++ occNameString (getOccName tv))
        TermVarTy tv ->
            case Map.lookup (uKey tv) env of
                Just e -> pureT e
                Nothing -> failT ("unbound term variable in SourceTable RHS: " ++ occNameString (getOccName tv))
        LitTy (NumTyLit n) -> pureT (FNum (fromIntegral n))
        TyConApp tc args
            | Just dc <- isPromotedDataCon_maybe tc
            , isVanillaDataCon dc
            , isVanillaAlgTyCon (dataConTyCon dc)
            , isBoxedDataTyCon (dataConTyCon dc) ->
                let visArgs = filterOutInvisibleTypes tc args
                 in bindT (mapMT (transFamRhsType ctx env) visArgs) $ \argsF ->
                        emitScottDataCon dc argsF
            | Just (ClosedTypeFamilyTyCon _) <- famTyConFlav_maybe tc ->
                let visArgs = filterOutInvisibleTypes tc args
                 in bindT (transFamTyCon ctx tc) $ \fnRef ->
                        bindT (mapMT (transFamRhsType ctx env) visArgs) $ \argsF ->
                            pureT (foldl' FApp fnRef argsF)
            | otherwise ->
                failT ("unsupported TyCon in SourceTable RHS: " ++ occNameString (getOccName tc))
        AppTy f a ->
            bindT (transFamRhsType ctx env f) $ \f' ->
                bindT (transFamRhsType ctx env a) $ \a' ->
                    pureT (FApp f' a')
        other ->
            failT ("unsupported type construct in SourceTable RHS: " ++ showSDocUnsafe (ppr other))

--------------------------------------------------------------------------------
-- Core Expression Translator
--------------------------------------------------------------------------------

collectUsedLocalIds :: TransCtx -> [Id] -> CoreExpr -> [Id]
collectUsedLocalIds ctx boundInit expr =
    let boundSet0 = Set.fromList (map uKey boundInit)
        go bset (Var v)
            | Set.member (uKey v) bset = []
            | Map.member (uKey v) (tcLocalVars ctx) = [v]
            | otherwise = []
        go _ (Lit _) = []
        go _ (Type _) = []
        go _ (Coercion _) = []
        go bset (Tick _ e) = go bset e
        go bset (Cast e _) = go bset e
        go bset (App f a) = go bset f ++ go bset a
        go bset (Lam b e) = go (Set.insert (uKey b) bset) e
        go bset (Let (NonRec b r) body) =
            go bset r ++ go (Set.insert (uKey b) bset) body
        go bset (Let (Rec bs) body) =
            let bset' = foldl' (\s (b, _) -> Set.insert (uKey b) s) bset bs
             in concatMap (go bset' . snd) bs ++ go bset' body
        go bset (Case sc b _ alts) =
            let bset' = Set.insert (uKey b) bset
             in go bset sc
                    ++ concatMap
                        ( \(Alt _ pvars rhs) ->
                            let bset'' = foldl' (\s pv -> Set.insert (uKey pv) s) bset' pvars
                             in go bset'' rhs
                        )
                        alts
        go bset (Pack _ _ e) = go bset e
        go bset (Unpack b1 b2 sc body) =
            go bset sc ++ go (Set.insert (uKey b1) (Set.insert (uKey b2) bset)) body
        dedupIds _ [] = []
        dedupIds seen (x : xs)
            | Set.member (uKey x) seen = dedupIds seen xs
            | otherwise = x : dedupIds (Set.insert (uKey x) seen) xs
     in dedupIds Set.empty (go boundSet0 expr)

transExpr :: TransCtx -> CoreExpr -> TransM FExpr
transExpr ctx expr0 =
    let expr = stripTicks expr0
     in case expr of
            Type _ -> failT "unexpected Type argument in value position"
            Coercion _ -> failT "unexpected Coercion argument in value position"
            Tick _ e -> transExpr ctx e
            Cast e co ->
                if coContainsUnivCo co
                    then failT "unsafe UnivCo cast rejected in GPU batch mode"
                    else transExpr ctx e
            Lit (LitNumber nt n) ->
                let isSigned = nt `elem` [LitNumInt, LitNumInt32, LitNumInt64]
                 in bindT (if isSigned then markUsedIntT else pureT ()) $ \_ ->
                        pureT (FNum (fromIntegral n))
            Lit lit ->
                failT ("unsupported literal in GPU batch mode: " ++ showSDocUnsafe (ppr lit))
            Var v -> transVar ctx v
            Lam b body
                | isTyVar b || isCoVar b || isDictId b || isDictTy (idType b) ->
                    transExpr ctx body
                | otherwise ->
                    case checkTypeSupported (idType b) of
                        Left err -> failT err
                        Right () ->
                            let nm = idVarName b
                                ctx' = ctx{tcLocalVars = Map.insert (uKey b) (FVar nm) (tcLocalVars ctx)}
                             in fmapT (FLam nm) (transExpr ctx' body)
            App _ _ ->
                case matchLitWord32 expr of
                    Just (w, isSigned) ->
                        bindT (if isSigned then markUsedIntT else pureT ()) $ \_ ->
                            pureT (FNum w)
                    Nothing ->
                        let (hd0, allArgs) = collectArgs expr
                            hd = stripTicks hd0
                            valArgs = stripNonValArgs allArgs
                         in case hd of
                                Var v ->
                                    case checkIdSafe v of
                                        Left err -> failT err
                                        Right () ->
                                            case tryKnownHead ctx v allArgs of
                                                Just m -> m
                                                Nothing ->
                                                    bindT (transVar ctx v) $ \hdF ->
                                                        bindT (mapMT (transExpr ctx) valArgs) $ \argsF ->
                                                            pureT (foldl' FApp hdF argsF)
                                _ ->
                                    bindT (transExpr ctx hd) $ \hdF ->
                                        bindT (mapMT (transExpr ctx) valArgs) $ \argsF ->
                                            pureT (foldl' FApp hdF argsF)
            Let (NonRec b rhs) body
                | isTyVar b || isCoVar b || isDictId b || isDictTy (idType b) ->
                    transExpr ctx body
                | otherwise ->
                    case checkTypeSupported (idType b) of
                        Left err -> failT err
                        Right () ->
                            bindT (transExpr ctx rhs) $ \rhsF ->
                                let nm = idVarName b
                                    ctx' = ctx{tcLocalVars = Map.insert (uKey b) (FVar nm) (tcLocalVars ctx)}
                                 in bindT (transExpr ctx' body) $ \bodyF ->
                                        pureT (FLet nm rhsF bodyF)
            Let (Rec binds) body ->
                let recBinders = map fst binds
                    fvIds =
                        let rawFvs = concatMap (collectUsedLocalIds ctx recBinders . snd) binds
                            dedup _ [] = []
                            dedup s (x : xs)
                                | Set.member (uKey x) s = dedup s xs
                                | otherwise = x : dedup (Set.insert (uKey x) s) xs
                         in dedup Set.empty rawFvs
                    fvNames = map idVarName fvIds
                    fvArgs = [Map.findWithDefault (FVar (idVarName x)) (uKey x) (tcLocalVars ctx) | x <- fvIds]
                    fvBindMap = Map.fromList [(uKey x, FVar (idVarName x)) | x <- fvIds]
                 in bindT (mapMT (\b -> freshIdent ("lrec_" ++ idVarName b)) recBinders) $ \defNames ->
                        let recApps =
                                [ (uKey b, foldl' FApp (FRef dnm) fvArgs)
                                | (b, dnm) <- zip recBinders defNames
                                ]
                            recInnerApps =
                                [ (uKey b, foldl' FApp (FRef dnm) (map FVar fvNames))
                                | (b, dnm) <- zip recBinders defNames
                                ]
                            rhsCtx = ctx{tcLocalVars = Map.union (Map.fromList recInnerApps) fvBindMap}
                            bodyCtx = ctx{tcLocalVars = Map.union (Map.fromList recApps) (tcLocalVars ctx)}
                         in bindT
                                ( mapMT
                                    ( \((b, rhs), dnm) ->
                                        case checkTypeSupported (idType b) of
                                            Left err -> failT err
                                            Right () ->
                                                bindT (transExpr rhsCtx rhs) $ \rhsF ->
                                                    addDefT dnm (foldr FLam rhsF fvNames)
                                    )
                                    (zip binds defNames)
                                )
                                $ \_ -> transExpr bodyCtx body
            Case scrut bndr _ alts ->
                transCase ctx scrut bndr alts
            Pack _ _ _ -> failT "unsupported dependent Pack in GPU batch mode"
            Unpack _ _ _ _ -> failT "unsupported dependent Unpack in GPU batch mode"

transCase :: TransCtx -> CoreExpr -> Id -> [CoreAlt] -> TransM FExpr
transCase ctx scrut bndr alts =
    bindT (transExpr ctx scrut) $ \scrutF ->
        let bName = idVarName bndr
            bUsed =
                any
                    ( \(Alt _ _ rhs) ->
                        not
                            ( null
                                ( collectUsedLocalIds
                                    (ctx{tcLocalVars = Map.singleton (uKey bndr) (FVar bName)})
                                    []
                                    rhs
                                )
                            )
                    )
                    alts
            bindScrut inner = if bUsed then FLet bName scrutF inner else inner
            scrutRef = if bUsed then FVar bName else scrutF
            ctxWithB = ctx{tcLocalVars = Map.insert (uKey bndr) (FVar bName) (tcLocalVars ctx)}
         in case alts of
                [] -> failT "empty Case expression (bottom) rejected in GPU batch mode"
                [Alt (DataAlt dc) [u] rhs]
                    | isTransparentNumericCon (occNameString (getOccName dc)) ->
                        let uNm = idVarName u
                            isSigned = occNameString (getOccName dc) `elem` ["I#", "IS"]
                            ctx' = ctxWithB{tcLocalVars = Map.insert (uKey u) (FVar uNm) (tcLocalVars ctxWithB)}
                         in bindT (if isSigned then markUsedIntT else pureT ()) $ \_ ->
                                fmapT (\bodyF -> bindScrut (FLet uNm scrutRef bodyF)) (transExpr ctx' rhs)
                [Alt (DataAlt dc) [a, b] rhs]
                    | occNameString (getOccName dc) == "(,)" ->
                        let aNm = idVarName a
                            bNm = idVarName b
                            ctx' =
                                ctxWithB
                                    { tcLocalVars =
                                        Map.insert (uKey a) (FVar aNm) $
                                            Map.insert (uKey b) (FVar bNm) (tcLocalVars ctxWithB)
                                    }
                         in fmapT (\bodyF -> bindScrut (FLetPair aNm bNm scrutRef bodyF)) (transExpr ctx' rhs)
                [Alt DEFAULT [] rhs] ->
                    fmapT (\bodyF -> FLet bName scrutF bodyF) (transExpr ctxWithB rhs)
                _ -> transMultiCase ctxWithB bName bindScrut scrutF scrutRef alts

transMultiCase ::
    TransCtx ->
    String ->
    (FExpr -> FExpr) ->
    FExpr ->
    FExpr ->
    [CoreAlt] ->
    TransM FExpr
transMultiCase ctxWithB bName bindScrut scrutF scrutRef alts =
    let defAlt = case [r | Alt DEFAULT [] r <- alts] of
            r : _ -> Just r
            [] -> Nothing
        nonDef = [a | a@(Alt con _ _) <- alts, con /= DEFAULT]
     in case nonDef of
            [] -> failT "unexpected DEFAULT-only multi-branch Case"
            Alt (LitAlt _) _ _ : _ ->
                case defAlt of
                    Nothing -> failT "non-exhaustive numeric literal Case rejected in GPU batch mode"
                    Just eDef -> do
                        let parseLitAlt (Alt (LitAlt (LitNumber _ n)) [] rhs) = Right (fromIntegral n :: Word32, rhs)
                            parseLitAlt _ = Left "unsupported literal alternative in Case"
                        case forM nonDef parseLitAlt of
                            Left err -> failT err
                            Right litPairs ->
                                bindT (transExpr ctxWithB eDef) $ \defF ->
                                    bindT
                                        ( mapMT
                                            (\(k, e) -> fmapT (\e' -> (k, e')) (transExpr ctxWithB e))
                                            litPairs
                                        )
                                        $ \litsF ->
                                            let buildChain [] = defF
                                                buildChain [(0, e0)] = FIf (FVar bName) defF e0
                                                buildChain ((k, ek) : rest) =
                                                    FIf (FOp2 FEq (FVar bName) (FNum k)) ek (buildChain rest)
                                             in pureT (FLet bName scrutF (buildChain litsF))
            Alt (DataAlt dc0) _ _ : _ ->
                let tc = dataConTyCon dc0
                    dcs = tyConDataCons tc
                 in if not (isVanillaAlgTyCon tc && isBoxedDataTyCon tc && all isVanillaDataCon dcs)
                        then failT ("unsupported ADT Case TyCon: " ++ occNameString (getOccName tc))
                        else
                            -- Peephole direct hardware boolean condition when matching Bool
                            if occNameString (getOccName tc) == "Bool"
                                then
                                    let fE = case [r | Alt (DataAlt dc) [] r <- nonDef, occNameString (getOccName dc) == "False"] of
                                            r : _ -> Just r
                                            [] -> defAlt
                                        tE = case [r | Alt (DataAlt dc) [] r <- nonDef, occNameString (getOccName dc) == "True"] of
                                            r : _ -> Just r
                                            [] -> defAlt
                                     in case (fE, tE) of
                                            (Just eF, Just eT) ->
                                                bindT (transExpr ctxWithB eF) $ \f' ->
                                                    bindT (transExpr ctxWithB eT) $ \t' ->
                                                        case peepholeBoolCond scrutF of
                                                            Just cond -> pureT (bindScrut (FIf cond t' f'))
                                                            Nothing -> pureT (bindScrut (FApp (FApp scrutRef f') t'))
                                            _ -> failT "non-exhaustive Bool Case rejected in GPU batch mode"
                                else bindT (mapMT (compileDataAlt ctxWithB nonDef defAlt) dcs) $ \brExprs ->
                                    pureT (bindScrut (foldl' FApp scrutRef brExprs))
            _ -> failT "unsupported Case alternative shape in GPU batch mode"
  where
    compileDataAlt cWithB nonDefAlts mbDef dc =
        let arity = dataConSourceArity dc
         in case [(pvars, rhs) | Alt (DataAlt d) pvars rhs <- nonDefAlts, d == dc] of
                (pvars, rhs) : _
                    | length pvars == arity ->
                        let pNames = map idVarName pvars
                            cAlt =
                                cWithB
                                    { tcLocalVars =
                                        foldl'
                                            (\m (pv, nm) -> Map.insert (uKey pv) (FVar nm) m)
                                            (tcLocalVars cWithB)
                                            (zip pvars pNames)
                                    }
                         in fmapT (\body -> foldr FLam body pNames) (transExpr cAlt rhs)
                _ ->
                    case mbDef of
                        Nothing ->
                            failT ("non-exhaustive Case missing constructor: " ++ occNameString (getOccName dc))
                        Just eDef ->
                            bindT (mapMT (\i -> freshIdent ("dw" ++ show i)) [0 .. arity - 1]) $ \wilds ->
                                fmapT (\body -> foldr FLam body wilds) (transExpr cWithB eDef)

{- | Translate a reified Core equality goal @(lhsCore, rhsCore)@ of result type
@resTy@ over quantified parameters @paramIds@ into a 'CompiledGpuGoal'.
Returns @Left reason@ when any construct falls outside the supported pure total
subset so the caller can fall back to the bytecode Kleene evaluator.
-}
translateGoalToFProg ::
    NameEnv (Id, CoreExpr) ->
    [(Var, Type, Id)] ->
    Type ->
    CoreExpr ->
    CoreExpr ->
    Either String CompiledGpuGoal
translateGoalToFProg localDefs paramIds resTy lhsCore rhsCore
    | length paramIds > 4 =
        Left "more than 4 quantified parameters; falling back to bytecode Kleene evaluator"
    | otherwise = do
        (resKind, _) <-
            maybe
                (Left ("unsupported result type for GPU batch: " ++ showSDocUnsafe (ppr resTy)))
                Right
                (classifyGpuValKind resTy)
        paramInfos <- forM paramIds $ \(origV, domTy, pid) ->
            case classifyGpuValKind domTy of
                Nothing ->
                    Left ("unsupported parameter type for GPU batch: " ++ showSDocUnsafe (ppr domTy))
                Just (kind, mbNatCons) ->
                    Right
                        CoreParamInfo
                            { cpiOrigVar = origV
                            , cpiParamId = pid
                            , cpiDomTy = domTy
                            , cpiKind = kind
                            , cpiNatCons = mbNatCons
                            }
        let paramNames = map (idVarName . cpiParamId) paramInfos
            initVarMap =
                Map.fromList
                    [ (uKey (cpiParamId info), FVar nm)
                    | (info, nm) <- zip paramInfos paramNames
                    ]
            ctx = TransCtx{tcLocalDefs = localDefs, tcLocalVars = initVarMap}
            st0 =
                TransState
                    { tsFresh = 0
                    , tsDefs = []
                    , tsVisitedIds = Map.empty
                    , tsVisitedFams = Map.empty
                    , tsUsedInt = resKind == GpuInt || any ((== GpuInt) . cpiKind) paramInfos
                    }
        (lhsF, st1) <- transExpr ctx lhsCore st0
        (rhsF, st2) <- transExpr ctx rhsCore st1
        let (eqDefs, eqExpr) = mkEqualityCheckFExpr resKind lhsF rhsF
            predLam = foldr FLam eqExpr paramNames
            prog = FProg (dedupFDefs (tsDefs st2 ++ eqDefs)) predLam
        Right
            CompiledGpuGoal
                { cggParams = paramInfos
                , cggResultKind = resKind
                , cggExactBitSemantics = not (tsUsedInt st2)
                , cggProg = prog
                }

--------------------------------------------------------------------------------
-- Materializing Decoded Counterexamples as Core Expressions
--------------------------------------------------------------------------------

{- | Build a closed GHC 'CoreExpr' representing the right-nested tuple
environment of concrete counterexample values matching @foldEnvComponents@.
-}
buildProbeEnvCoreExpr :: Platform -> [CoreParamInfo] -> [GpuProbeVal] -> Maybe CoreExpr
buildProbeEnvCoreExpr _ [] [] = Just (Var unitDataConId)
buildProbeEnvCoreExpr plat infos vals
    | length infos /= length vals = Nothing
    | otherwise = do
        valExprs <- zipWithM (buildOne plat) infos vals
        pure (foldRightPairs valExprs)
  where
    zipWithM f xs ys = sequence (zipWith f xs ys)

    foldRightPairs [] = Var unitDataConId
    foldRightPairs [e] = e
    foldRightPairs (e : rest) =
        let restE = foldRightPairs rest
            pairDc = tupleDataCon Boxed 2
         in mkCoreApps (Var (dataConWorkId pairDc)) [Type (exprType e), Type (exprType restE), e, restE]

    buildOne :: Platform -> CoreParamInfo -> GpuProbeVal -> Maybe CoreExpr
    buildOne _ info (PvWord32 w) =
        case splitTyConApp_maybe (coreFullView (cpiDomTy info)) of
            Just (tc, [])
                | Just dc <- tyConSingleDataCon_maybe tc ->
                    Just (App (Var (dataConWorkId dc)) (Lit (mkLitWord32Wrap (toInteger w))))
            _ -> Nothing
    buildOne p _ (PvInt i) =
        Just (mkIntExpr p (toInteger i))
    buildOne _ _ (PvBool b) =
        Just (Var (dataConWorkId (if b then trueDataCon else falseDataCon)))
    buildOne _ info (PvNat k) =
        case cpiNatCons info of
            Just (zDc, sDc) -> Just (buildPeano k (Var (dataConWorkId zDc)) (Var (dataConWorkId sDc)))
            Nothing -> Nothing

    buildPeano :: Word32 -> CoreExpr -> CoreExpr -> CoreExpr
    buildPeano n0 zExpr sExpr = go n0 zExpr
      where
        go 0 !acc = acc
        go !k !acc = go (k - 1) (App sExpr acc)
