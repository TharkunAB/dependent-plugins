# dependent-gpu-plugin

`dependent-gpu-plugin` compiles ordinary Dependent Haskell functions to static
Geometry of Interaction (GoI) and Lafont Interaction Net programs at compile
time. It exposes user entry points in `Dependent.GoI` and a GHC Core-to-Core
plugin in `Dependent.Plugin.GoI`. Compiled programs execute through
`dependent-gpu` on `CUDA`, `AVX512`, `WebGPU`, `DeltaVM` (`DeltaLoopedTP`),
or pure `CPU`.

## Quick Start (`cabal.project`)

Point Cabal at `dependent.head.hackage` (`https://dh-hackage.tharkun.se/`) to
install `dependent-gpu-plugin` and `dependent-gpu` with a Dependent Haskell GHC
compiler:

```cabal
packages: .

repository head.hackage.ghc.haskell.org
  url: https://ghc.gitlab.haskell.org/head.hackage/
  secure: True
  key-threshold: 3
  root-keys:
    f76d08be13e9a61a377a85e2fb63f4c5435d40f8feb3e12eb05905edb8cdea89
    26021a13b401500c8eb2761ca95c61f2d625bfef951b939a8124ed12ecf07329
    7541f32a4ccca4f97aea3b22f5e593ba2c0267546016b992dfadcd2fe944e55d

repository dependent.head.hackage
  url: https://dh-hackage.tharkun.se/
  secure: True
  key-threshold: 3
  root-keys:
    1ad4d9522ed07750746d4c5fca5fe2dc72f47ba643f9eb337a7b332cb50db4c3
    650abe1aaf95bfe819c0b6d5f41f756ac71652ea3e62064ad4eb00805bcec45d
    fc14639fb76e8b8d3e6b9fcfbdc16c8a095483438642a8291a6da37c8d9643cb

active-repositories:
  hackage.haskell.org,
  head.hackage.ghc.haskell.org:merge,
  dependent.head.hackage:override

-- Enable native backends on dependent-gpu as needed (default is pure CPU):
-- package dependent-gpu
--   flags: +cuda +avx512
```

Add `dependent-base`, `dependent-gpu >= 0.2`, and `dependent-gpu-plugin >= 0.1`
to `build-depends` in your `.cabal` file, then run `cabal update` and
`cabal build -w /path/to/ghc`.

## Complete Runnable Example

The plugin intercepts `runViaGoI*` and `runViaGoIL*` call sites, checks that
each offloaded function stays inside the total pure subset, and splices a
static serialized Interaction Net template. Offloaded functions never recompile
at runtime and never fall back silently to host GHC execution.

```haskell
{-# LANGUAGE LogicalTypes #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.GoI -fplugin-opt=Dependent.Plugin.GoI:superopt #-}

module Main (main) where

import Data.Bits (xor)
import Data.Nat.Dependent (Nat (..))
import Data.Word (Word32)
import Dependent.GoI (
    GoIBackend (..),
    GoIConfig (..),
    GoIEngine (..),
    GoIMode (..),
    defaultGoIConfig,
    runViaGoI,
    runViaGoIBatchWith,
    runViaGoILBoolBatchWith,
    runViaGoILNatBatchWith,
 )
import GHC.TerminationMode (L)

-- Polymorphic entry point: validated at compile time by Dependent.Plugin.GoI.
-- Local let-bindings lower to Lafont DUP sharing.
poly :: Word32 -> Word32
poly x =
    let y = x * 3 + 5
     in (y * y) `xor` x

-- Closed-structural logical %L functions: enforced by both GHC LogicalTypes
-- and Dependent.Plugin.GoI.
notL :: Bool %L -> Bool
notL True = False
notL False = True

addNat :: Nat -> Nat -> Nat
addNat Zero y = y
addNat (Succ k) y = Succ (addNat k y)

addTwoL :: Nat %L -> Nat
addTwoL n = addNat n (Succ (Succ Zero))

main :: IO ()
main = do
    -- Default config: Auto backend (CUDA -> AVX512 -> WebGPU -> CPU), INet, Primops.
    y <- runViaGoI poly 7

    -- Explicit CUDA batch offload (falls back cleanly if built with CPU only when
    -- using goiBackend = Auto, or select CPU / AVX512 / WebGPU directly).
    let cfgCuda = defaultGoIConfig{goiBackend = CUDA, goiEngine = INet, goiMode = Primops}
    ys <- runViaGoIBatchWith cfgCuda poly [1, 2, 3, 4]

    -- Pure 0-ALU Interaction Net execution on closed-structural %L Bool and Nat functions.
    let cfgPure = defaultGoIConfig{goiBackend = Auto, goiEngine = INet, goiMode = Pure}
    bs <- runViaGoILBoolBatchWith cfgPure notL [True, False]
    ns <- runViaGoILNatBatchWith cfgPure addTwoL [Zero, Succ Zero, Succ (Succ Zero)]

    -- Certified 6-layer DeltaLoopedTP GoI-VM (orthogonal-key DeltaNet fast weights).
    let cfgDvm =
            defaultGoIConfig
                { goiBackend = Auto
                , goiEngine = DeltaVM
                , goiMode = Pure
                , goiDeltaCap = 24
                , goiDeltaTicks = 512
                }
    bsDvm <- runViaGoILBoolBatchWith cfgDvm notL [True, False]
    print (y, ys, bs, ns, bsDvm)
```

> **Note on `%L` arrows:** GHC `LogicalTypes` (`GHC-89317`) restricts `A %L -> B`
> to closed structural algebraic types such as `Bool` and `Nat`. Use
> `runViaGoILBool*` and `runViaGoILNat*` for `%L` functions, and use
> `runViaGoI*` / `runViaGoIBatchWith` for `Word32`, `Int`, pairs, lists, and
> `GoITree`.

## Plugin Options

Pass options with `-fplugin-opt=Dependent.Plugin.GoI:<opt>`:

- `primops` (default): allow 32-bit `Word32` and `Int` hardware arithmetic and
  comparisons.
- `pure`: restrict offloaded functions to pure `CON`/`DUP`/`ERA` combinators
  (`Bool`, `Nat`, pairs, lists, `GoITree`). Any hardware numeric type or primop
  fails compilation.
- `superopt`: apply linear beta/let contraction and dead-definition pruning at
  compile time before splicing the static template.
- `trace`: print compile-time rewrite statistics (definition count, combinator
  tier, serialized byte count) during compilation.

## Compile-Time Rejection Rules

The plugin rejects unsupported code at compile time with a clear error instead
of emitting unsafe casts or silent CPU fallbacks:

- `IO`, `State#`, `ST`, mutable references, and `unsafePerformIO`.
- Partial operations (`error`, `undefined`, `patError`, non-exhaustive `case`).
- Bindings whose GHC `TotalityInfo` is `VerdictNotTotal`.
- Any `UnivCo` cast inside an offloaded term or type.
- Hardware numeric types (`Word32`, `Int`) when `:pure` is active.

## Backends, Engines, and Modes

Enable native compute backends when building `dependent-gpu` (all flags default
to `False` so plain builds require no C, Vulkan, CUDA, or OpenMP headers):

- **Pure CPU (default):** no extra flags; runs the total Haskell reference
  reducer on native GHC and WebAssembly GHC.
- **`-f+cuda`:** compiles emitted CUDA C via `nvcc --ptx` and loads
  `libcuda.so.1` via `dlopen` at runtime.
- **`-f+avx512`:** compiles emitted 16-wide AVX-512 + OpenMP C via `gcc` and
  loads the shared object via `dlopen`.
- **`-f+wgpu`:** links `libwgpu_native` for portable WebGPU WGSL execution on
  Vulkan, Metal, D3D12, or headless CI Lavapipe.

Choose the engine and lowering mode in `GoIConfig`:

- **`goiEngine = INet` (default):** full Lafont Interaction Calculus (`CON`,
  `DUP`, `ERA`, plus `NUM`/`OP2`/`OP1`/`SWI`/`REF` in `Primops` mode). Supports
  optimal `DUP` sharing, recursion, and arbitrary `GoICodec` types.
- **`goiEngine = DeltaVM`:** certified 6-layer looped transformer with
  orthogonal-key DeltaNet fast-weight RAM (`DeltaLoopedTP`). Requires
  `goiMode = Pure` and pure `Bool`/`Nat` outputs.
- **`goiMode = Primops` vs `Pure`:** use `Primops` for fast 32-bit numeric
  workloads; use `Pure` when you need zero hardware ALU cells (for example
  pure GoI visualization or `DeltaVM` execution).

## When to Use `runViaGoI` (and When Not To)

Use `dependent-gpu-plugin` and `Data.GPU.GoI` when your workload benefits from
graph reduction or lock-step symbolic batching:

- **Optimal higher-order sharing (`DUP`):** `let`-shared higher-order
  composition and dependent type conversion checking (`O(k)` interactions
  instead of `O(2^k)` STG beta-reduction; measured `3,000x–29,000x+` faster
  than strict GHC `-O2`).
- **Large heterogeneous functional batches:** scoring tens of thousands of
  distinct candidate programs in one GPU dispatch (program synthesis, parallel
  symbolic evaluation).
- **Lock-step `DeltaVM` batches:** running thousands of pure GoI combinator
  graphs through the certified 6-layer DeltaNet transformer kernel on CUDA or
  AVX-512.

Prefer other tools when they fit better:

- **Flat dense numeric arrays (`vecAdd`, reductions, matrix ops):** write a
  typed kernel directly in `Data.GPU.Kernel.Dependent` (or `dependent-accelerate`)
  instead of routing through Interaction Nets.
- **Small, shallow, non-shared CPU loops:** ordinary strict GHC `-O2` avoids
  graph encoding and host-to-device transfer overhead.

## Testing

```bash
cabal test -w /path/to/ghc dependent-gpu-plugin
```

Pass `GHC_UNDER_TEST=/path/to/ghc` and `GHC_PLUGIN_TEST_ARGS="..."` to run the
compile-time negative rejection fixtures (`NegPartial`, `NegIncomplete`,
`NegPurePrimop`) in addition to positive parity tests.
