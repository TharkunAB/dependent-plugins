# dependent-ott

> **Note:** Vibecoded experiment — an exploratory GHC plugin testing how far `typeEvalPlugin` and `tcPlugin` can approximate Observational Type Theory (OTT) in Dependent Haskell, not a faithful kernel implementation of `TT^obs`.

`dependent-ott` is a **reflection-free** Observational Type Theory (OTT) library (`Dependent.OTT`) and companion GHC plugin (`Dependent.Plugin.OTT`) for Dependent Haskell (`-XDependentTypes`).

It is inspired by Altenkirch, McBride, and Swierstra (*Observational Equality, Now!*, PLPV 2007) and Pujet and Tabareau (*Observational Equality: Now for Good*, POPL 2022), implemented via GHC's `typeEvalPlugin` and `tcPlugin` hooks.

Version `0.2.2.0` uses the totality API in Dependent GHC `17a91696fa` (interface format 84).

## Where this diverges from real OTT (`TT^obs`)

GHC Core is System FC, not a dedicated OTT kernel. Keep these concrete divergences in mind:

- **No native `SProp` universe in GHC Core:** `ObsEqRep` lives in `Type` (`() :: Type`, `Void :: Type`, tuples, functions), not a definitionally irrelevant strict-proposition sort `SProp`. The `tcPlugin` approximates `SProp` proof irrelevance by discharging Wanted `[W] p ~# q` equalities across the closed `ObsProp` fragment (`x :~=: y`, `ObsEqRep a x y`, `()`, `Void`, tuples of `ObsProp`, and functions/`foreach` returning `ObsProp`), but GHC's built-in `eqType` and `OpenTypeEval` do not treat `SProp` terms as definitionally irrelevant everywhere without a kernel sort.
- **Separate type-level `Coe` and term-level `coe`/`substObs`:** GHC plugins cannot add a single kernel eliminator that computes identically in both Core terms and open types. Type-level `Coe` reduces via `typeEvalPlugin` on canonical ground types (`Bool`, `Nat`, `()`, `Ordering`, `Void`, nullary ADTs — **not** open type variables, matching real OTT where regularity on open `a` is only propositional) and structurally on pairs, `Maybe`, lists, and `Either`. Term-level `coe`/`substObs` are explicit functions implemented with `Representational` casts.
- **Laziness and function proofs:** Term-level `coe` and `substObs` deeply force structural proof representations (nested tuples and inner `(:~=:)` witnesses down to `()` / `Void`) before casting, so fake proofs such as `MkObsEq (undefined, undefined) :: (Int, Bool) :~=: (Bool, Int)` diverge safely rather than segfaulting. For function proofs `(f :: a %U -> b) :~=: g`, Haskell can only force the outer closure to WHNF, not all inputs.

## Reflection-free design (not Nuprl/ETT)

Extensional Type Theory (Nuprl/ETT) includes an equality reflection rule that turns a propositional equality proof `p : x = y` into a judgmental equality `x ≡ y`, making typechecking undecidable. `dependent-ott` does **not** perform equality reflection:

- Constructing `notNotId :: (not . not) :~=: id` **never** makes `(not . not) ~# id` or `Prop (not . not) ~# Prop id` hold judgmentally in GHC.
- Both `Refl :: (not . not) :~: id` and `Refl :: Prop (not . not) :~: Prop id` are rejected, and returning a `Prop (not . not)` directly as a `Prop id` is rejected.
- Transport and coercion are always **explicit** term-level eliminators (`substObs notNotId px`, `substObsSym notNotId py`, `coe eq x`, or pure structural `coePair`/`coeMaybe`/`coeList`/`coeEither`/`coeFun`).
- `Dependent.Plugin.OTT`'s `tcPlugin` emits `Nominal` `~#` coercions **only** for `SProp`-style proof irrelevance (`ObsUip` and bare `p ~# q` when both `p` and `q` have the exact same observational equality type `x :~=: y`). Explicit eliminators (`ObsCoe`, `ObsTransport`) return strict term-level functions implemented via `Representational` casts — never `:~:` or `~#`.

## Quick example

The primary observational equality type is the poly-kinded infix operator `(:~=:)`, which infers the carrier type automatically and works directly with standard `Prelude` functions:

```haskell
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT #-}

module Example where

import Prelude (Bool (..), Int, id (..), not (..), (.) (..))
import Dependent.OTT (ObsIso (..), coe, funext, substObs, substObsSym, type (:~=:) (..))

notNotId :: (not . not) :~=: id
notNotId = funext go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~=: id b
    go True = MkObsEq ()
    go False = MkObsEq ()

notSelfIso :: ObsIso Bool Bool
notSelfIso = MkObsIso not not notNotId notNotId

data Prop (f :: Bool -> Bool) = MkProp Int

-- Explicit reflection-free transport (Prop (not . not) and Prop id stay distinct)
transportProp :: Prop (not . not) -> Prop id
transportProp = substObs notNotId

transportPropSym :: Prop id -> Prop (not . not)
transportPropSym = substObsSym notNotId

coerceAlong :: (a :~=: b) -> a -> b
coerceAlong = coe
```

## Architecture

- **`Dependent.OTT`**:
  - `type (:~=:) :: forall {a :: Type}. a -> a -> Type`: poly-kinded infix observational equality operator (also aliased as `ObsEq` and explicit-carrier `ObsEqOf`), zero-cost injective wrapper over `ObsEqRep`.
  - `ObsEqRep (a :: Type) (x :: a) (y :: a) :: Type`: open type family computed by structural induction on `a`. Function equality is extensional: `ObsEqRep (a %U -> b) f g = foreach (x :: a) -> (f x :~=: g x)`.
  - `funext` and `happly`: definitional function extensionality and pointwise application with inferred types.
  - `Coe p x`, `CoeFst p`, `CoeSnd p`, `CoeMaybeElem p`, `CoeListElem p`, `CoeEitherLeft p`, `CoeEitherRight p`: poly-kinded type-level OTT coercion computation families.
  - Pure structural term-level coercions (`coePair`, `coeMaybe`, `coeList`, `coeEither`, `coeFun`) and heterogeneous observational equality (`HEq`, `heqRefl`, `cohHEq`, `cohRefl`).
  - `HasObsEq`, `ObsIso`, `substObs`, `substObsSym`, `coe`, `castObs`, `obsUip` — all with inferred kind/type arguments.
- **`Dependent.Plugin.OTT`**:
  - **`typeEvalPlugin`**: reduces stuck `ObsEqRep` on arbitrary user algebraic datatypes (same constructor -> tuple of field `(:~=:)`s; distinct constructors -> `Void`), reduces `ObsEqRep Type` structurally, and evaluates `Coe` regularity (`Coe p x ==> x`) and structural coercion on pairs, `Maybe`, lists, and `Either`.
  - **`tcPlugin`**: discharges `SProp`-style proof irrelevance (`ObsUip` and bare `p ~# q` strictly on `x :~=: y`) and totality-gated explicit term-level `Representational` eliminators (`ObsCoe`, `ObsTransport`).

## POPL 2006 moral contract

Haskell permits non-termination and strictness observation (`seq undefined ()` versus `seq (\x -> undefined) ()`). Observational equality in `dependent-ott` follows the fast-and-loose moral reasoning contract of Danielsson, Hughes, Jansson, and Gibbons (*Fast and Loose Reasoning is Morally Correct*, POPL 2006):

- Observational function equality `(f :: a %U -> b) :~=: g` asserts pointwise agreement on total, finite inputs (`foreach (x :: a) -> (f x :~=: g x)`).
- It abstracts over `seq` observation of `undefined` versus `\x -> undefined`.
- Both the `typeEvalPlugin` (`tec_lookup_totality`) and the `tcPlugin` (`totalityInfo`) check GHC totality metadata (`GHC.Types.Totality`) on every function referenced in reduced or transported terms before emitting a `UnivCo (PluginProv "dependent-ott-...")` coercion:
  - Functions with `VerdictNotTotal` are always rejected.
  - The default `moral` policy accepts `VerdictTotal`, `VerdictUnknown`, and `TotalityUnchecked`. `VerdictUnknown` means GHC could not verify totality. This policy allows standard `Prelude` functions such as `not`, `(.)`, and `id`.
  - `-fplugin-opt=Dependent.Plugin.OTT:strict-total` rejects `VerdictUnknown` and requires `VerdictTotal` for imported functions in reduced or transported terms. Compile defining modules with `-fwrite-totality`, or use the certified combinators re-exported from `Dependent.OTT`.
- Term-level eliminators (`coe`, `substObs`, `substObsSym`) force the proof argument to WHNF before casting, so passing a divergent fake proof of an uninhabited equality (`'True :~=: 'False`) diverges rather than coercing silently.

## Plugin options

Pass options with `-fplugin-opt=Dependent.Plugin.OTT:<opt>`:

- Use `moral` (default) to allow unchecked and unknown functions. The plugin rejects `VerdictNotTotal`.
- Use `strict-total` to require recorded totality for imported functions. The plugin rejects `VerdictUnknown`.
- Use `allow-assuming` with `strict-total` to allow `VerdictTotalAssuming` (functions relying on `TERMINATING` pragmas).
- `trace`: print `typeEvalPlugin` rewrites, totality checks, and discharged constraints to `stderr`.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
