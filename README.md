# dependent-plugins

This repository hosts the typechecker and type-evaluation plugin monorepo for Dependent Haskell (`TharkunAB/dependent-ghc`), organized as five top-level Cabal packages:

- **`dependent-obs-eq`** (`dependent-obs-eq/`): observational-equivalence and counterexample-refutation typechecker plugin (`Dependent.Plugin.ObsEq`) and combinator library (`Dependent.ObsEq`). It discharges algebraic consequences of Given equalities via Knuth-Bendix completion, refutes false stuck equalities with shrunk counterexamples, evaluates strong three-valued Kleene approximations over total and partial inputs, and discharges explicit observational-equivalence witnesses.
- **`dependent-liquid-haskell-plugin`** (`dependent-liquid-haskell-plugin/`): Liquid Haskell refinement and proof bridge (`Dependent.Plugin.Liquid`, `Dependent.Liquid`, `Dependent.Liquid.ProofCombinators`). It discharges explicit equality and refinement obligations during typechecking and verifies them with Liquid Haskell's termination checker, Proof by Logical Evaluation (PLE), and Z3 through `liquidhaskell-boot` and `liquid-fixpoint`.
- **`dependent-eqsat`** (`dependent-eqsat/`): equality-saturation typechecker plugin (`Dependent.Plugin.EqSat`), law-registration and proof-witness library (`Dependent.EqSat`), and binder-aware higher-order equality solver (`Dependent.EqSat.HigherOrder`). It combines sorted e-graphs (`Data.CFTA.EGraph`), proof-producing congruence closure (`Data.CFTA.EGraph.Proof`), and slotted e-graphs (`Data.CFTA.SlottedEGraph`) to emit pure System FC coercions (`strict-fc`) and zero-`UnivCo` Core proof terms (`EqSatProof`).
- **`dependent-ott`** (`dependent-ott/`): Observational Type Theory (OTT) equality library (`Dependent.OTT`) and GHC `typeEvalPlugin` + `tcPlugin` (`Dependent.Plugin.OTT`). It provides the poly-kinded infix observational equality operator `(:~=:)`, aliased as `ObsEq` (wrapping `ObsEqRep`), with definitional function extensionality (`funext`), observational isomorphisms (`ObsIso`), `typeEvalPlugin` reduction for arbitrary user-defined algebraic datatypes, `ObsEqRep Type`, and `Coe p x` regularity/structural coercion, plus totality-gated transport (`substObs`, `substObsSym`, `castObs`), term coercion (`coe`), and UIP (`obsUip`) under the POPL 2006 fast-and-loose moral contract.
- **`dependent-xtt`** (`dependent-xtt/`): Exact Type Theory (XTT) path library (`Dependent.XTT`) and GHC `typeEvalPlugin` + `tcPlugin` (`Dependent.Plugin.XTT`). It provides the exact cubical interval `I`, syntactic type lines (`EvalLine`), the poly-kinded infix homogeneous path operator `(:~>:)` (aliased as `Path`) and dependent paths (`PathP`) with definitional function extensionality (`funExtPath`), `typeEvalPlugin` evaluation of `PathAt p i`, `PathPAt p i`, and `CoeI` regularity/structural coercion, plus totality-gated boundary-sensitive exactness / UIP (`pathUip`, `pathPUip`, bare `p ~# q`), path transport (`substPath`, `substPathSym`, `castPath`), and line coercion (`coePath`) under the POPL 2006 fast-and-loose moral contract.

## Packages and modules

| Package | Exposed modules |
| --- | --- |
| `dependent-obs-eq` | `Dependent.ObsEq`, `Dependent.Plugin.ObsEq` |
| `dependent-liquid-haskell-plugin` | `Dependent.Liquid`, `Dependent.Liquid.ProofCombinators`, `Dependent.Plugin.Liquid` |
| `dependent-eqsat` | `Dependent.EqSat`, `Dependent.EqSat.HigherOrder`, `Dependent.Plugin.EqSat` |
| `dependent-ott` | `Dependent.OTT`, `Dependent.Plugin.OTT` |
| `dependent-xtt` | `Dependent.XTT`, `Dependent.Plugin.XTT` |

## Primer: OTT, XTT, and Liquid

GHC's built-in equality `(:~:)` is intensional (syntactic): two expressions `not . not` and `id` return the same result for every `Bool`, and `plus m n` equals `plus n m`, but GHC cannot close `(not . not) :~: id` or `plus m n :~: plus n m` with `Refl` alone. These three plugins extend Dependent Haskell with distinct equality and verification theories:

| Package | Equality / witness | What it gives you | Compiler hooks | Soundness basis |
| --- | --- | --- | --- | --- |
| `dependent-ott` | `x :~=: y` (`ObsEq`) | Structural equality on any ADT, definitional `funext`, type-directed `Coe`, UIP | `typeEvalPlugin` + `tcPlugin` | POPL 2006 moral contract (`VerdictTotal` gate) |
| `dependent-xtt` | `x :~>: y` (`Path`), `PathP` | Cubical interval `I`, endpoint computation, regular line coercion, boundary-sensitive UIP | `typeEvalPlugin` + `tcPlugin` | POPL 2006 moral contract (`VerdictTotal` gate) |
| `dependent-liquid-haskell-plugin` | `x :~: y`, `Refined a p` | SMT/PLE arithmetic and inductive proofs, refinement subset types `{v : a \| p v}` | `tcPlugin` + `typeCheckResultAction` | Full-Core Liquid Haskell + Z3 check before codegen |

### Observational Type Theory (`dependent-ott`)

In OTT (Altenkirch, McBride, and Swierstra 2007; Pujet and Tabareau 2022), equality is defined by structural recursion on the carrier type (`ObsEqRep`, wrapped in the poly-kinded infix operator `(:~=:)`):

- Values of an algebraic datatype are equal when they share a constructor and their fields are observationally equal; distinct constructors reduce to `Void`.
- Functions are equal when they agree pointwise: `(f :~=: g)` computes to `foreach (x :: a) -> (f x :~=: g x)`, so function extensionality (`funext`) is definitional rather than an axiom.
- Type-level coercion (`Coe p x`) reduces by the structure of the type and collapses to `x` when the endpoints match, with uniqueness of identity proofs (`obsUip`).

```haskell
notNotId :: (not . not) :~=: id
notNotId = funext go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~=: id b
    go True  = MkObsEq ()
    go False = MkObsEq ()

transportProp :: Prop (not . not) -> Prop id
transportProp = substObs notNotId
```

The `typeEvalPlugin` unfolds `ObsEqRep` on arbitrary user datatypes and evaluates open `Coe` regularity; the `tcPlugin` discharges `substObs`, `coe`, and `obsUip` after checking `GHC.Types.Totality` metadata.

### Exact Type Theory (`dependent-xtt`)

In XTT (Sterling, Angiuli, and Gratzer, FSCD 2019 / JFP 2022), equality uses a cubical interval `I` (`I0`, `I1`), paths `x :~>: y` (and dependent paths `PathP l x y` over type lines `l`), plus **exactness** (boundary-sensitive UIP: any two paths with the same endpoints are equal, eliminating higher coherence towers):

- **Boundary equations:** evaluating a path at an endpoint computes directly (`PathAt p 'I0 :~: x`, `PathAt p 'I1 :~: y`).
- **Regular line coercion:** coercing along a type line from `r` to `r` computes to the identity (`CoeI l r r x :~: x`), even for open `l` and `r`.
- **Function extensionality:** `FunPath` makes `funExtPath` a constructor rather than an axiom.

```haskell
notNotPath :: (not . not) :~>: id
notNotPath = funExtPath go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~>: id b
    go True  = ReflPath
    go False = ReflPath

boundary0 :: forall a (x :: a) (y :: a) (p :: x :~>: y). PathAt p 'I0 :~: x
boundary0 = Refl

coeReg :: forall l (r :: I) (x :: EvalLine l r). CoeI l r r x :~: x
coeReg = Refl
```

In short: OTT computes equality by induction on **types** (`ObsEqRep`), whereas XTT computes equality via **interval endpoints and type lines** (`PathAt`, `CoeI`) and enforces UIP via boundary-sensitive exactness.

### Liquid Haskell (`dependent-liquid-haskell-plugin`)

Instead of changing the equality type, `dependent-liquid-haskell-plugin` keeps GHC's standard `(:~:)` alongside refinement subset values (`Refined a p`) and discharges proof obligations with Liquid Haskell's Proof by Logical Evaluation (PLE) and Z3:

```haskell
depPlusComm :: foreach (m :: Nat) (n :: Nat) -> plus m n :~: plus n m
depPlusComm Zero n     = depPlusRightZero n &: liquid
depPlusComm (Succ m) n = depPlusComm m n &: depPlusSuccRight n m &: liquid

vecComm :: foreach (m :: Nat) (n :: Nat) -> Vec Int (plus m n) -> Vec Int (plus n m)
vecComm m n xs = castLiquid (byLiquid (plusComm m n)) xs
```

Liquid uses a two-phase `tcPlugin` + `typeCheckResultAction` architecture rather than `typeEvalPlugin`. `typeEvalPlugin` targets directed, terminating reduction of a single stuck type-family application during typechecking, whereas Liquid verifies undirected SMT/PLE equalities (`givens ⊨ lhs == rhs`) and refinement predicates over the complete desugared Core module before code generation.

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
