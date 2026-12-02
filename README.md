# dependent-plugins

This repository hosts the typechecker plugin monorepo for Dependent Haskell (`TharkunAB/dependent-ghc`), organized as three top-level Cabal packages:

- **`dependent-obs-eq`** (`dependent-obs-eq/`): observational-equivalence and counterexample-refutation typechecker plugin (`Dependent.Plugin.ObsEq`) and combinator library (`Dependent.ObsEq`). It discharges algebraic consequences of Given equalities via Knuth-Bendix completion, refutes false stuck equalities with shrunk counterexamples, evaluates strong three-valued Kleene approximations over total and partial inputs, and discharges explicit observational-equivalence witnesses.
- **`dependent-liquid-haskell-plugin`** (`dependent-liquid-haskell-plugin/`): Liquid Haskell refinement and proof bridge (`Dependent.Plugin.Liquid`, `Dependent.Liquid`, `Dependent.Liquid.ProofCombinators`). It discharges explicit equality and refinement obligations during typechecking and verifies them with Liquid Haskell's termination checker, Proof by Logical Evaluation (PLE), and Z3 through `liquidhaskell-boot` and `liquid-fixpoint`.
- **`dependent-eqsat`** (`dependent-eqsat/`): equality-saturation typechecker plugin (`Dependent.Plugin.EqSat`), law-registration and proof-witness library (`Dependent.EqSat`), and binder-aware higher-order equality solver (`Dependent.EqSat.HigherOrder`). It combines sorted e-graphs (`Data.CFTA.EGraph`), proof-producing congruence closure (`Data.CFTA.EGraph.Proof`), and slotted e-graphs (`Data.CFTA.SlottedEGraph`) to emit pure System FC coercions (`strict-fc`) and zero-`UnivCo` Core proof terms (`EqSatProof`).

## Packages and modules

| Package | Exposed modules |
| --- | --- |
| `dependent-obs-eq` | `Dependent.ObsEq`, `Dependent.Plugin.ObsEq` |
| `dependent-liquid-haskell-plugin` | `Dependent.Liquid`, `Dependent.Liquid.ProofCombinators`, `Dependent.Plugin.Liquid` |
| `dependent-eqsat` | `Dependent.EqSat`, `Dependent.EqSat.HigherOrder`, `Dependent.Plugin.EqSat` |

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
