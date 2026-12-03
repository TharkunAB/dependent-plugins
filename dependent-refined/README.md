# dependent-refined

Native Liquid Types for Dependent Haskell, built directly on `-XDependentTypes`,
GHC's `SourceTable` and `TotalityInfo` metadata, and `liquid-fixpoint` (SMT-LIB2
and NNF Horn-clause solver over Z3). This package has no dependency on
`liquidhaskell-boot`.

## Architecture

`dependent-refined` combines a lightweight library (`Dependent.Refined`) with a
four-layer GHC plugin (`Dependent.Plugin.Refined`) and a standalone
`totalityCheckPlugin`-ready analyzer (`Dependent.Plugin.Refined.Totality`):

1. **Layer 1 — Native refinement types (`Dependent.Refined`)**
   - `Refined a p` and the infix alias `a :| p` pair a retained `foreach (x :: a)`
     value with a zero-bit nominal equality proof `p x :~: 'True`.
   - `Valid b` and `SmtEq x y` carry implicit refinement and equality obligations.
   - `LiquidChc a p` marks expressions verified by the Core Horn pass.
   - `decide` provides path-sensitive branching that introduces `Valid b` in the
     true branch and `Valid (Not b)` in the false branch.
   - Promoted operators cover mathematical `Integer` (`(.>)`, `(.>=)`, `(./=)`,
     `(.+)`, ...), fixed-width 64-bit `Int` (`gtInt`, `addInt`, ...),
     `Natural` (`gtNat`, `addNat`, ...), and `Bool` (`notB`, `andB`, `orB`).

2. **Layer 2 — Pure `typeEvalPlugin` predicate algebra**
   - Reduces syntactic identities (`And p 'True ==> p`, `And p 'False ==> 'False`,
     `And p p ==> p`, `Or p 'False ==> p`, `Not (Not p) ==> p`, `Imp p p ==> 'True`,
     `Sub a p p ==> 'True`) without calling the solver.

3. **Layer 3 — `liquid-fixpoint` SMT `tcPlugin` with zero-`reflect` PLE and totality gating**
   - Discharges `Valid`, `SmtEq`, and `Valid (Sub a p q)` from in-scope GHC
     `InertSet` Givens via `Language.Fixpoint.Smt.Interface`.
   - Models `Integer` in LIA (`Int`) and fixed-width 64-bit `Int` honestly in
     `BitVec Size64` by default, catching 64-bit overflow counterexamples.
   - Unfolds ordinary Haskell functions directly from GHC's `SourceTable` closed
     type families (`-fwrite-source-equations`) and exposed Core unfoldings
     (`-O1`) without `{-@ reflect @-}` pragmas.
   - Checks GHC's `TotalityInfo` (`-fwrite-totality`) before unfolding: functions
     marked `VerdictNotTotal` are always rejected, and `strict-total` rejects
     unknown verdicts and unchecked imports.
   - Reports Z3 counterexamples directly in GHC type errors.

4. **Layer 4 — Read-only Core Horn pass (`installCoreToDos`)**
   - Runs at the head of `installCoreToDos` before Phase 0 inlines `refineChc`
     and returns `ModGuts` unmodified.
   - Translates unannotated local recursive functions (including polymorphic
     `AbsBinds` wrappers, tail-recursive, and non-tail-recursive loops) into
     `liquid-fixpoint` NNF Horn queries (`Language.Fixpoint.Horn.Types`) with
     KVars and solves them via `Language.Fixpoint.Horn.Solve` before STG and
     code generation.
   - Aborts compilation before code generation when `liquid-fixpoint` refutes
     the safety constraint.

5. **GHC totality hook and standalone analyzer (`Dependent.Plugin.Refined.Totality`)**
   - Standalone three-way verdict (`RefinedTotal | RefinedNotTotal | RefinedUnknown`)
     verifying numeric/lexicographic ranking measures (`gcd`, `divMod`, `lex`)
     and refinement-unreachable partial branches.
   - GHC's `totalityCheckPlugin` hook checks supported recursive bindings
     after GHC reports an unknown verdict. It checks every recursive call
     for a decreasing nonnegative rank. A rank can use `Integer` arguments,
     checked constructor measures, or an ordered pair of these ranks.
     The hook checks non-tail and mutual calls in the supported fragment.
   - Compile with `-fwrite-totality` to publish a proof as
     `total (plugin [Dependent.Plugin.Refined])`. Importing modules can use
     the verdict with `strict-total` and `-ferase-total-proofs`.

## Constructor measures

Use a `measure=` option to assign a rank to each finite total argument of
an algebraic datatype. Each constructor clause gives a constant and a
coefficient for each direct recursive field it uses. Field indices start
at zero. The following measure gives `Heavy rest` a larger rank than
`Light rest` for every finite total `rest`.

```haskell
{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined #-}
{-# OPTIONS_GHC -fplugin-opt=Dependent.Plugin.Refined:measure=Fuel/Done:0/Heavy:2+1@0/Light:1+1@0 #-}

module Weighted (Fuel (..), weighted) where

import GHC.Num.Integer (integerAdd)

data Fuel = Done | Heavy Fuel | Light Fuel

{-# TOTAL weighted #-}
weighted :: Fuel -> Integer
weighted Done = 0
weighted (Heavy rest) = integerAdd 1 (weighted (Light rest))
weighted (Light rest) = weighted rest
```

Supply one clause for every constructor. The checker verifies the exact
constructor fields and proves that each clause is nonnegative when its
recursive field ranks are nonnegative. It uses constructor equations only
where the Core code constructs or matches those constructors. It supports
monomorphic bindings over ordinary lifted datatypes with direct recursive
fields and boxed `Integer` and `Bool` payloads. For mutually recursive
bindings, it checks at most 32 scalar or ordered pair candidates using
argument positions shared by every binding. It has no summaries for
opaque helpers. Unsupported calls, untrusted rewrite rules, and unproved
ranks leave the verdict unknown.

## Quick Example

```haskell
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined #-}

module Example where

import Dependent.Refined

-- Implicit refinement subtyping: Valid (y .> 0) entails Valid (y ./= 0).
safeDiv :: Integer -> foreach (y :: Integer) -> (Valid (y ./= 0)) => Integer
safeDiv x y = x `div` y

divByPositive :: Integer -> foreach (y :: Integer) -> (Valid (y .> 0)) => Integer
divByPositive x y = safeDiv x y

-- Path-sensitive branching via decide.
safeDivOrZero :: Integer -> foreach (y :: Integer) -> Integer
safeDivOrZero x y = decide (y .> 0) (safeDiv x y) 0

-- First-class refined containers and subtyping coercion.
posValues :: [Integer :| (.> 0)]
posValues = [refine 1, refine 2, refine 42]

widen :: (Integer :| (.> 0)) -> (Integer :| (.>= 0))
widen = weaken

-- Unannotated local recursive loop verified by Core CHC / Z3 Spacer.
countUp ::
    foreach (n :: Integer) ->
    (Valid (n .>= 0)) =>
    Integer ->
    Integer :| (.>= 0)
countUp n acc0 =
    refineChc (go (if acc0 >= 0 then acc0 else 0) n)
  where
    go acc k =
        if k <= 0
            then acc
            else go (acc + 1) (k - 1)
```

## Plugin Options

Pass options with `-fplugin-opt=Dependent.Plugin.Refined:<opt>`:

| Option | Default | Effect |
| --- | --- | --- |
| `moral` | default | Reject `VerdictNotTotal`. Accept `VerdictTotal`, `VerdictUnknown`, and `TotalityUnchecked`. |
| `strict-total` | off | Require `VerdictTotal` on all imported functions. |
| `allow-assuming` | off | Accept `VerdictTotalAssuming` under `strict-total`. |
| `bv64` | default | Encode fixed-width `Int` as `(_ BitVec 64)`. |
| `int-unbounded` | off | Encode `Int` as unbounded SMT `Int`. |
| `ple-depth=N` | `3` | Bounded PLE unfolding fuel. |
| `measure=Type/Constructor:constant+coefficient@field/...` | none | Check an affine rank on the constructors of one datatype. |
| `timeout=N` | `5` | Per-query Z3 timeout in seconds. |
| `z3=PATH` | auto | Explicit Z3 binary path (otherwise checks `Z3_PATH`, `PATH`, `$HOME/.local/bin/z3`). |
| `trace` | off | Print SMT/CHC queries and Spacer-inferred invariants to `stderr`. |

## Requirements

- Dependent Haskell GHC (`-XDependentTypes`, `-fwrite-source-equations`,
  `-fwrite-totality`).
- Z3 with Spacer support (tested with Z3 5.3.0).
