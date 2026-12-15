# dependent-plugins

This repository hosts typechecker, type-evaluation, hole-fit, and Core plugins for Dependent Haskell (`TharkunAB/dependent-ghc`), organized as nine top-level Cabal packages:

- **`dependent-obs-eq`** (`dependent-obs-eq/`): observational-equivalence and counterexample-refutation typechecker plugin (`Dependent.Plugin.ObsEq`) and combinator library (`Dependent.ObsEq`). It discharges algebraic consequences of Given equalities via Knuth-Bendix completion, refutes false stuck equalities with shrunk counterexamples, evaluates strong three-valued Kleene approximations over total and partial inputs, and discharges explicit observational-equivalence witnesses.
- **`dependent-refined`** (`dependent-refined/`): native Liquid Types library (`Dependent.Refined`) and four-layer GHC plugin (`Dependent.Plugin.Refined`, with a `totalityCheckPlugin` hook for `Integer`, machine `Int`, `Natural`, checked ADT/constructor measures, polymorphic structural ranks, and verified helper-bound recursion) built directly on `-XDependentTypes`, GHC's `SourceTable` and `TotalityInfo` metadata, and `liquid-fixpoint` over Z3 — with zero `liquidhaskell-boot` dependency. It combines native `Refined` / `(:|)` types and implicit `Valid` constraints, a pure `typeEvalPlugin` predicate algebra, a `tcPlugin` with honest 64-bit `BitVec Size64` `Int` modeling and zero-`reflect` `SourceTable`/Core-unfolding PLE, and a read-only `installCoreToDos` Horn pass (`Language.Fixpoint.Horn.Solve`) that infers inductive invariants for unannotated local recursive loops.
- **`dependent-liquid-haskell-plugin`** (`dependent-liquid-haskell-plugin/`): legacy Liquid Haskell bridge (`Dependent.Plugin.Liquid`, `Dependent.Liquid`, `Dependent.Liquid.ProofCombinators`). It discharges explicit equality and refinement obligations during typechecking by invoking Liquid Haskell's full pipeline (`liquidhaskell-boot` and `liquid-fixpoint`) with Z3.
- **`dependent-eqsat`** (`dependent-eqsat/`): equality-saturation typechecker plugin (`Dependent.Plugin.EqSat`), law-registration and proof-witness library (`Dependent.EqSat`), and binder-aware higher-order equality solver (`Dependent.EqSat.HigherOrder`). It combines sorted e-graphs (`Data.CFTA.EGraph`), proof-producing congruence closure (`Data.CFTA.EGraph.Proof`), and slotted e-graphs (`Data.CFTA.SlottedEGraph`) to emit pure System FC coercions (`strict-fc`) and zero-`UnivCo` Core proof terms (`EqSatProof`).
- **`dependent-gpu-plugin`** (`dependent-gpu-plugin/`): Core-to-Core plugin (`Dependent.Plugin.GoI`) and logical-mode entry points (`Dependent.GoI`) that validate ordinary Dependent Haskell `%L` functions in the total logical subset, compile them at compile time into static Geometry of Interaction and Lafont Interaction Net graphs, and execute them on `CUDA`, `AVX512`, `WebGPU`, `DeltaVM`, or pure `CPU` via `dependent-gpu` with zero runtime re-compilation and zero `UnivCo`.
- **`dependent-ott`** (`dependent-ott/`): *(vibecoded experiment)* reflection-free Observational Type Theory (OTT) equality library (`Dependent.OTT`) and GHC `typeEvalPlugin` + `tcPlugin` (`Dependent.Plugin.OTT`). It explores how far `typeEvalPlugin` and `tcPlugin` can approximate OTT in Dependent Haskell: poly-kinded infix `(:~=:)`, definitional `funext`, `ObsIso`, structural term coercions, `HEq`, `typeEvalPlugin` reduction for user ADTs, `ObsEqRep Type`, and canonical-ground/structural `Coe`, plus `ObsProp` proof irrelevance and deep-forcing explicit `Representational` eliminators under the POPL 2006 moral contract.
- **`dependent-xtt`** (`dependent-xtt/`): *(vibecoded experiment)* reflection-free Exact Type Theory (XTT) path library (`Dependent.XTT`) and GHC `typeEvalPlugin` + `tcPlugin` (`Dependent.Plugin.XTT`). It explores how far `typeEvalPlugin` and `tcPlugin` can approximate XTT in Dependent Haskell: modeled interval `I`, syntactic type lines (`EvalLine`), poly-kinded infix `(:~>:)` and `PathP` with definitional `funExtPath`, structural line coercions, `typeEvalPlugin` evaluation of `PathAt`, `PathPAt`, and `CoeI`, plus boundary-sensitive exactness / UIP and explicit `Representational` eliminators under the POPL 2006 moral contract.
- **`dependent-proof-search`** (`dependent-proof-search/`): bounded backward-chaining proof-search hole-fit plugin (`Dependent.Plugin.ProofSearch`). It synthesizes multi-step proofs and suggests congruence and transitivity subgoal refinements over in-scope bindings, GADT constructors, and `foreach` lemmas via GHC's `HoleFitPlugin` interface (`tcCheckHoleFit`, `withoutUnification`, and `tcRewriteFamilyAxioms`).
- **`dependent-productivity`** (`dependent-productivity/`): Core plugin (`Dependent.Plugin.Productivity`) for local productivity checks on closed streams with lazy tails and Boolean heads. It checks finite spine observations and can also check that each observed head evaluates to a Boolean value.

## Packages and modules

| Package | Exposed modules |
| --- | --- |
| `dependent-obs-eq` | `Dependent.ObsEq`, `Dependent.Plugin.ObsEq` |
| `dependent-refined` | `Dependent.Refined`, `Dependent.Plugin.Refined`, `Dependent.Plugin.Refined.Totality` |
| `dependent-liquid-haskell-plugin` | `Dependent.Liquid`, `Dependent.Liquid.ProofCombinators`, `Dependent.Plugin.Liquid` |
| `dependent-eqsat` | `Dependent.EqSat`, `Dependent.EqSat.HigherOrder`, `Dependent.Plugin.EqSat` |
| `dependent-gpu-plugin` | `Dependent.GoI`, `Dependent.Plugin.GoI` |
| `dependent-ott` | `Dependent.OTT`, `Dependent.Plugin.OTT` |
| `dependent-xtt` | `Dependent.XTT`, `Dependent.Plugin.XTT` |
| `dependent-proof-search` | `Dependent.Plugin.ProofSearch` |
| `dependent-productivity` | `Dependent.Plugin.Productivity` |

See each package's README for a primer and examples: [`dependent-obs-eq`](dependent-obs-eq/README.md), [`dependent-refined`](dependent-refined/README.md), [`dependent-liquid-haskell-plugin`](dependent-liquid-haskell-plugin/README.md), [`dependent-eqsat`](dependent-eqsat/README.md), [`dependent-gpu-plugin`](dependent-gpu-plugin/README.md), [`dependent-ott`](dependent-ott/README.md), [`dependent-xtt`](dependent-xtt/README.md), [`dependent-proof-search`](dependent-proof-search/README.md), and [`dependent-productivity`](dependent-productivity/README.md).

## Building and testing

The project `cabal.project` configures the GHC 10.1 overlay repositories (`head.hackage.ghc.haskell.org` and `dependent.head.hackage` at `https://dh-hackage.tharkun.se/`).

> **Note on `cfta:egraph`:** `dependent-eqsat` depends on the `cfta:egraph` sublibrary (`Data.CFTA.EGraph.Proof` and `Data.CFTA.SlottedEGraph`). Until `cfta` is published to `dependent.head.hackage` or upstream Hackage, `cabal.project` pins it via `source-repository-package` from `TharkunAB/cfta` `main`.

Build, test, and generate Haddock documentation with a Dependent Haskell GHC compiler:

```bash
cabal update
cabal build -w /path/to/ghc all
cabal test -w /path/to/ghc all
cabal haddock -w /path/to/ghc --with-haddock=/path/to/haddock \
  --haddock-hyperlink-source --haddock-quickjump \
  --haddock-html-location='https://dh-hackage.tharkun.se/package/$pkg-$version/docs' \
  all
```

`dependent-refined` and `dependent-liquid-haskell-plugin` require `z3` on `PATH` (or configured via `Z3_PATH` / `-fplugin-opt=Dependent.Plugin.Refined:z3=...`) for SMT and Horn verification tests.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
