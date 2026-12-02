# dependent-plugins

This repository hosts the typechecker, type-evaluation, and hole-fit plugin monorepo for Dependent Haskell (`TharkunAB/dependent-ghc`), organized as six top-level Cabal packages:

- **`dependent-obs-eq`** (`dependent-obs-eq/`): observational-equivalence and counterexample-refutation typechecker plugin (`Dependent.Plugin.ObsEq`) and combinator library (`Dependent.ObsEq`). It discharges algebraic consequences of Given equalities via Knuth-Bendix completion, refutes false stuck equalities with shrunk counterexamples, evaluates strong three-valued Kleene approximations over total and partial inputs, and discharges explicit observational-equivalence witnesses.
- **`dependent-liquid-haskell-plugin`** (`dependent-liquid-haskell-plugin/`): Liquid Haskell refinement and proof bridge (`Dependent.Plugin.Liquid`, `Dependent.Liquid`, `Dependent.Liquid.ProofCombinators`). It discharges explicit equality and refinement obligations during typechecking and verifies them with Liquid Haskell's termination checker, Proof by Logical Evaluation (PLE), and Z3 through `liquidhaskell-boot` and `liquid-fixpoint`.
- **`dependent-eqsat`** (`dependent-eqsat/`): equality-saturation typechecker plugin (`Dependent.Plugin.EqSat`), law-registration and proof-witness library (`Dependent.EqSat`), and binder-aware higher-order equality solver (`Dependent.EqSat.HigherOrder`). It combines sorted e-graphs (`Data.CFTA.EGraph`), proof-producing congruence closure (`Data.CFTA.EGraph.Proof`), and slotted e-graphs (`Data.CFTA.SlottedEGraph`) to emit pure System FC coercions (`strict-fc`) and zero-`UnivCo` Core proof terms (`EqSatProof`).
- **`dependent-ott`** (`dependent-ott/`): reflection-free Observational Type Theory (OTT) equality library (`Dependent.OTT`) and GHC `typeEvalPlugin` + `tcPlugin` (`Dependent.Plugin.OTT`). It provides the poly-kinded infix observational equality operator `(:~=:)`, aliased as `ObsEq` (wrapping `ObsEqRep`), with definitional function extensionality (`funext`), observational isomorphisms (`ObsIso`), structural term coercions (`coePair`, `coeMaybe`, `coeList`, `coeEither`, `coeFun`), heterogeneous equality (`HEq`), `typeEvalPlugin` reduction for arbitrary user-defined algebraic datatypes, `ObsEqRep Type`, and `Coe p x`, plus `SProp` proof irrelevance (`obsUip`) and totality-gated explicit term-level `Representational` eliminators (`substObs`, `substObsSym`, `coe`, `castObs`) under the POPL 2006 fast-and-loose moral contract.
- **`dependent-xtt`** (`dependent-xtt/`): reflection-free Exact Type Theory (XTT) path library (`Dependent.XTT`) and GHC `typeEvalPlugin` + `tcPlugin` (`Dependent.Plugin.XTT`). It provides the exact cubical interval `I`, syntactic type lines (`EvalLine`), the poly-kinded infix homogeneous path operator `(:~>:)` (aliased as `Path`) and dependent paths (`PathP`) with definitional function extensionality (`funExtPath`), structural line coercions (`coeConst`, `coePairL`, `coeMaybeL`, `coeListL`, `coeFunL`), `typeEvalPlugin` evaluation of `PathAt p i`, `PathPAt p i`, and `CoeI`, plus boundary-sensitive exactness / UIP (`pathUip`, `pathPUip`, bare `p ~# q`) and totality-gated explicit term-level `Representational` eliminators (`substPath`, `substPathSym`, `castPath`, `coeEndpoints`, `coePath`) under the POPL 2006 fast-and-loose moral contract.
- **`dependent-proof-search`** (`dependent-proof-search/`): bounded backward-chaining proof-search hole-fit plugin (`Dependent.Plugin.ProofSearch`). It synthesizes multi-step proofs and suggests congruence and transitivity subgoal refinements over in-scope bindings, GADT constructors, and `foreach` lemmas via GHC's `HoleFitPlugin` interface (`tcCheckHoleFit`, `withoutUnification`, and `tcRewriteFamilyAxioms`).

## Packages and modules

| Package | Exposed modules |
| --- | --- |
| `dependent-obs-eq` | `Dependent.ObsEq`, `Dependent.Plugin.ObsEq` |
| `dependent-liquid-haskell-plugin` | `Dependent.Liquid`, `Dependent.Liquid.ProofCombinators`, `Dependent.Plugin.Liquid` |
| `dependent-eqsat` | `Dependent.EqSat`, `Dependent.EqSat.HigherOrder`, `Dependent.Plugin.EqSat` |
| `dependent-ott` | `Dependent.OTT`, `Dependent.Plugin.OTT` |
| `dependent-xtt` | `Dependent.XTT`, `Dependent.Plugin.XTT` |
| `dependent-proof-search` | `Dependent.Plugin.ProofSearch` |

See each package's README for a primer and examples: [`dependent-obs-eq`](dependent-obs-eq/README.md), [`dependent-liquid-haskell-plugin`](dependent-liquid-haskell-plugin/README.md), [`dependent-eqsat`](dependent-eqsat/README.md), [`dependent-ott`](dependent-ott/README.md), [`dependent-xtt`](dependent-xtt/README.md), and [`dependent-proof-search`](dependent-proof-search/README.md).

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

`dependent-liquid-haskell-plugin` requires `z3` on `PATH` for Liquid Haskell verification tests.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
