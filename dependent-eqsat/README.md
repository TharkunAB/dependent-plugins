# dependent-eqsat

`dependent-eqsat` is an equality-saturation typechecker plugin (`Dependent.Plugin.EqSat`) and proof-combinator library (`Dependent.EqSat`, `Dependent.EqSat.HigherOrder`) for Dependent Haskell (`-XDependentTypes`).

## Features

- **Two-stage equality saturation**: saturates ground goals with `Data.CFTA.EGraph` and replays only the proved pair in `Data.CFTA.EGraph.Proof` to extract a minimal congruence-closure `ProofTree`.
- **Automatic rule harvesting**: extracts rewrite rules from in-scope Given equalities, reachable closed type-family (`SourceTable`) axioms, and user-certified `EqSatLaw` witnesses in the lexical scope.
- **Pure System FC coercions (`strict-fc`)**: proofs that use only Givens and closed type-family axioms compile to System FC `Coercion` terms with zero `UnivCo`s.
- **Zero-`UnivCo` Core proof terms (`EqSatProof`)**: explicit goals requested through `eqSat`, `castEqSat`, `eqSatCast`, and `usingEqSat` compile the `ProofTree` into a Core expression that invokes `unEqSatLaw`, `sym`, `trans`, and `cong`. This eliminates `UnivCo`s even when the proof uses inductive `foreach` laws.
- **Higher-order binder-aware solving**: `Dependent.EqSat.HigherOrder` uses `Data.CFTA.SlottedEGraph` to solve alpha-equivalence and equational rewrites under `ForAllTy`, `DepFunTy`, and `FunTy` binders.

## Quick example

```haskell
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.EqSat -fplugin-opt=Dependent.Plugin.EqSat:strict-fc #-}

module Example where

import Data.Type.Equality ((:~:))
import Dependent.EqSat (EqSatLaw (..), castEqSat)

-- Register verified inductive proofs in scope:
lawPlusAssoc ::
    EqSatLaw (foreach (a :: Nat) (b :: Nat) (c :: Nat) -> plus (plus a b) c :~: plus a (plus b c))
lawPlusAssoc = EqSatLaw plusAssoc

lawPlusComm ::
    EqSatLaw (foreach (a :: Nat) (b :: Nat) -> plus a b :~: plus b a)
lawPlusComm = EqSatLaw plusComm

-- Discharge a multi-step AC transport with zero UnivCos:
reassocVec ::
    foreach (n :: Nat) (m :: Nat) (k :: Nat) ->
    Vec a (plus n (plus m k)) ->
    Vec a (plus (plus k n) m)
reassocVec _ _ _ = castEqSat
```

## Plugin options

Pass options with `-fplugin-opt=Dependent.Plugin.EqSat:<opt>`:

- `strict-fc`: refuse `UnivCo` for bare wanted equalities; allow only pure System FC coercions and zero-`UnivCo` `EqSatProof` terms.
- `trace`: print discharged equalities and extracted proof trees to `stderr`.
- `iters=N`: maximum equality saturation iterations (default `10`).
- `nodes=N`: maximum e-nodes per saturation run (default `4000`).
- `matches=N`: backoff match threshold per rule (default `500`).

## License

BSD-3-Clause. See [LICENSE](LICENSE).
