# dependent-liquid-haskell-plugin

`dependent-liquid-haskell-plugin` bridges [Liquid Haskell](https://ucsd-progsys.github.io/liquidhaskell/) (`liquidhaskell-boot`, `liquidhaskell`, `liquid-prelude`, and `liquid-fixpoint`) into Dependent Haskell (`-XDependentTypes` on `ghc-10.1`).

The plugin lets Dependent Haskell programs discharge propositional equalities (`lhs :~: rhs`), transport indexed types (`Vec a n`), and construct refinement subset values (`Refined a p`) using Liquid Haskell's Proof by Logical Evaluation (PLE), Z3, and `{-@ ... @-}` specifications.

## Primer: How Liquid Haskell bridges into Dependent Haskell

Unlike OTT (`dependent-ott`) and XTT (`dependent-xtt`), which introduce new extensional or cubical equality types, `dependent-liquid-haskell-plugin` keeps GHC's standard `(:~:)` alongside first-class refinement subset values (`Refined a p`) and delegates proof obligations to Liquid Haskell's PLE and Z3 solver.

The plugin uses a **two-phase `tcPlugin` + `typeCheckResultAction` architecture** (rather than `typeEvalPlugin`):

1. **During typechecking (`tcPlugin`):** explicit bridge constraints (`byLiquid`, `liquid`, `liquidAssume`, `refine`) and eligible ground equalities under `policy=auto` emit nominal `UnivCo` evidence and record a pending obligation (quantified variables, active Given equalities, optional `Proof` term, and target equation). Speculative hole-fit probes are ignored.
2. **After typechecking (`typeCheckResultAction`):** before `LiquidHaskellBoot` runs `liquid-fixpoint` and Z3, the plugin injects each recorded obligation as a synthetic Core binding with a refinement signature and PLE pragma. If Liquid Haskell reports `Unsafe` or `Crash` on any obligation or user specification, compilation fails before code generation.

Why not `typeEvalPlugin`? `typeEvalPlugin` handles directed, terminating reduction of a single stuck type-family application mid-typechecking, whereas Liquid verifies undirected SMT/PLE equalities (`givens ⊨ lhs == rhs`, such as `plus m n == plus n m`) and refinement predicates over the complete desugared Core module.

## Quick start

### 1. Import verified Liquid Haskell lemmas (`byLiquid`)

Write equational proofs with `Dependent.Liquid.ProofCombinators` and lift them into Dependent Haskell `:~:` witnesses:

```haskell
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}

{-@ LIQUID "--ple" @-}

module ExampleVec where

import Dependent.Liquid (Proof, byLiquid, castLiquid)
import Dependent.Liquid.ProofCombinators (QED (..), trivial, (***), (===), (?))

data Nat = Zero | Succ Nat

data Vec a (n :: Nat) where
  VNil  :: Vec a Zero
  VCons :: a -> Vec a n -> Vec a (Succ n)

{-@ reflect plus @-}
plus :: Nat -> Nat -> Nat
plus Zero n     = n
plus (Succ m) n = Succ (plus m n)

{-@ plusRightZero :: m:ExampleVec.Nat -> { plus m Zero == m } @-}
plusRightZero :: Nat -> Proof
plusRightZero Zero     = trivial
plusRightZero (Succ m) = plusRightZero m

{-@ plusSuccRight :: m:ExampleVec.Nat -> n:ExampleVec.Nat -> { plus m (Succ n) == Succ (plus m n) } @-}
plusSuccRight :: Nat -> Nat -> Proof
plusSuccRight Zero _     = trivial
plusSuccRight (Succ m) n = plusSuccRight m n

{-@ plusComm :: m:ExampleVec.Nat -> n:ExampleVec.Nat -> { plus m n == plus n m } @-}
plusComm :: Nat -> Nat -> Proof
plusComm Zero n = plusRightZero n
plusComm (Succ m) n =
  plus (Succ m) n
    === Succ (plus m n) ? plusComm m n
    === Succ (plus n m) ? plusSuccRight n m
    === plus n (Succ m) *** QED

vecComm :: foreach (m :: Nat) (n :: Nat) -> Vec Int (plus m n) -> Vec Int (plus n m)
vecComm m n xs = castLiquid (byLiquid (plusComm m n)) xs
```

### 2. Direct PLE + Z3 equalities (`liquid`, `liquidRefl`) and inductive chaining (`&:`)

Discharge arithmetic and single-step PLE equalities directly, or chain inductive `:~:` hypotheses strictly with `(&:)`:

```haskell
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}

{-@ LIQUID "--ple" @-}

module ExampleChaining where

import Data.Type.Equality ((:~:))
import Dependent.Liquid (liquid, usingLiquid, (&:))

data Nat = Zero | Succ Nat

plus :: Nat -> Nat -> Nat
plus Zero n     = n
plus (Succ m) n = Succ (plus m n)

depPlusRightZero :: foreach (m :: Nat) -> plus m Zero :~: m
depPlusRightZero Zero     = liquid
depPlusRightZero (Succ m) = usingLiquid (depPlusRightZero m) liquid

depPlusSuccRight :: foreach (m :: Nat) (n :: Nat) -> plus m (Succ n) :~: Succ (plus m n)
depPlusSuccRight Zero _     = liquid
depPlusSuccRight (Succ m) n = depPlusSuccRight m n &: liquid

depPlusComm :: foreach (m :: Nat) (n :: Nat) -> plus m n :~: plus n m
depPlusComm Zero n     = depPlusRightZero n &: liquid
depPlusComm (Succ m) n = depPlusComm m n &: depPlusSuccRight n m &: liquid
```

### 3. Refinement subset types (`Refined`)

Represent `{ v : a | p v }` as a first-class Dependent Haskell GADT `Refined a p`:

```haskell
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}

{-@ LIQUID "--ple" @-}

module ExampleRefined where

import Dependent.Liquid (Refined, refine, withRefined)

data Nat = Zero | Succ Nat

plus :: Nat -> Nat -> Nat
plus Zero n     = n
plus (Succ m) n = Succ (plus m n)

isPosNat :: Nat -> Bool
isPosNat Zero     = False
isPosNat (Succ _) = True

mkPosTwo :: Refined Nat isPosNat
mkPosTwo = refine (Succ (Succ Zero))

addPosNat :: Refined Nat isPosNat -> Refined Nat isPosNat -> Refined Nat isPosNat
addPosNat x y =
  withRefined x (\a -> withRefined y (\b -> refine (plus a b)))
```

### 4. Explicit trust boundary for `assume` specifications (`liquidAssume`)

`byLiquid` rejects unverified `{-@ assume ... @-}` specifications. To import an external axiom intentionally, call `liquidAssume`:

```haskell
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}

module ExampleAssume where

import Data.Type.Equality ((:~:))
import Dependent.Liquid (Proof, liquidAssume)
import Dependent.Liquid.ProofCombinators (trivial)

data Nat = Zero | Succ Nat

{-@ measure opaqueFn :: ExampleAssume.Nat -> ExampleAssume.Nat @-}
opaqueFn :: Nat -> Nat
opaqueFn x = x
{-# NOINLINE opaqueFn #-}

{-@ assume opaqueAx :: n:ExampleAssume.Nat -> { opaqueFn n == n } @-}
opaqueAx :: Nat -> Proof
opaqueAx _ = trivial

useAssumed :: foreach (n :: Nat) -> opaqueFn n :~: n
useAssumed n = liquidAssume (opaqueAx n)
```

## Plugin options

Pass options via `-fplugin-opt=Dependent.Plugin.Liquid:<opt>`:

| Option | Description |
| --- | --- |
| `policy=explicit` | Default. Only discharge explicit `Dependent.Liquid` constraints (`LiquidEq`, `LiquidProof`, `LiquidAssume`). |
| `policy=auto` | Also discharge ground Wanted nominal equalities `[W] lhs ~# rhs` when proven valid by Liquid Haskell. |
| `ple-fuel=N` | Default PLE unfolding fuel (default: `8`). |
| `timeout-ms=N` | Default per-query Z3 timeout in milliseconds (default: `2000`). |
| `allow-assume` | Allow `byLiquid` to accept `{-@ assume ... @-}` specs without `liquidAssume`. |
| `--<lh-flag>` | Forward `--<lh-flag>` directly to `LiquidHaskellBoot` (for example `--counter-examples` or `--no-totality`). |

## Building and testing

Build and run the test suite with the Dependent Haskell (`ghc-10.1`) compiler and `dependent.head.hackage` overlay configured in `cabal.project`:

```bash
cabal test --ghc-options="-dcore-lint -dstg-lint" --test-show-details=direct
```
