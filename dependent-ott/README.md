# dependent-ott

`dependent-ott` is a **reflection-free** Observational Type Theory (OTT) library (`Dependent.OTT`) and companion GHC plugin (`Dependent.Plugin.OTT`) for Dependent Haskell (`-XDependentTypes`).

It follows Altenkirch, McBride, and Swierstra (*Observational Equality, Now!*, PLPV 2007) and Pujet and Tabareau (*Observational Equality: Now for Good*, POPL 2022), implemented via GHC's `typeEvalPlugin` and `tcPlugin` hooks.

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
  - Under the default `moral` policy, `VerdictTotal` and `TotalityUnchecked` (allowing standard `Prelude` functions like `not`, `(.)`, and `id`) are accepted.
  - Under `-fplugin-opt=Dependent.Plugin.OTT:strict-total`, every imported function referenced in a reduced or transported term must carry `VerdictTotal` (compile defining modules with `-fwrite-totality`, or use the certified combinators re-exported from `Dependent.OTT`).
- Term-level eliminators (`coe`, `substObs`, `substObsSym`) force the proof argument to WHNF before casting, so passing a divergent fake proof of an uninhabited equality (`'True :~=: 'False`) diverges rather than coercing silently.

## Plugin options

Pass options with `-fplugin-opt=Dependent.Plugin.OTT:<opt>`:

- `moral` (default): reject `VerdictNotTotal` functions; accept `VerdictTotal` and `TotalityUnchecked`.
- `strict-total`: require `VerdictTotal` on all imported function symbols in reduced or transported terms.
- `allow-assuming`: permit `VerdictTotalAssuming` (functions relying on `TERMINATING` pragmas).
- `trace`: print `typeEvalPlugin` rewrites, totality checks, and discharged constraints to `stderr`.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
