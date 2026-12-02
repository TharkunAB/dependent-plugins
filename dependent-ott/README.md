# dependent-ott

`dependent-ott` is an Observational Type Theory (OTT) library (`Dependent.OTT`) and companion GHC plugin (`Dependent.Plugin.OTT`) for Dependent Haskell (`-XDependentTypes`).

It follows the observational equality architecture of Altenkirch, McBride, and Swierstra (2007) and Pujet and Tabareau (2022), implemented via GHC's `typeEvalPlugin` and `tcPlugin` hooks.

## Primer: What is OTT?

GHC's built-in equality `(:~:)` is intensional (syntactic): two functions such as `not . not` and `id` produce the same output for every `Bool`, but GHC cannot prove `(not . not) :~: id` with `Refl`.

Observational Type Theory (OTT) defines equality by **structural recursion on the type** (`ObsEqRep`, wrapped in the poly-kinded infix operator `(:~=:)`):

- **Algebraic datatypes:** two values are equal when they share the same constructor and their fields are observationally equal; distinct constructors reduce to `Void`.
- **Pairs and sums:** equality reduces componentwise.
- **Functions:** `(f :~=: g)` computes to `foreach (x :: a) -> (f x :~=: g x)`. Function extensionality (`funext`) is therefore definitional rather than an axiom.
- **Coercion and UIP:** given `p :: a :~=: b`, coercion (`Coe p x`) computes by structure of the type and reduces to `x` when the endpoints match; any two proofs of `x :~=: y` are equal (`obsUip`).

In GHC, `typeEvalPlugin` handles the directed type-level computation rules (`ObsEqRep` on arbitrary user ADTs and open `Coe` regularity), while `tcPlugin` discharges transport (`substObs`, `castObs`), term coercion (`coe`), and `obsUip` after checking `GHC.Types.Totality` metadata.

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
  - `Coe p x`, `CoeFst p`, `CoeSnd p`, `CoeMaybeElem p`, `CoeListElem p`: poly-kinded type-level OTT coercion computation families.
  - `HasObsEq`, `ObsIso`, `cohRefl`, `substObs`, `substObsSym`, `castObs`, `withObsEq`, `coe`, `obsUip` — all with inferred kind/type arguments.
- **`Dependent.Plugin.OTT`**:
  - **`typeEvalPlugin`**: reduces stuck `ObsEqRep` on arbitrary user algebraic datatypes (same constructor -> tuple of field `(:~=:)`s; distinct constructors -> `Void`), reduces `ObsEqRep Type` structurally, and evaluates `Coe` regularity (`Coe p x ==> x`) and structural coercion on pairs, `Maybe`, and lists.
  - **`tcPlugin`**: discharges `ObsTransport`, `ObsCoe`, `ObsUip`, bare transport (`p x ~# p y`), and bare UIP (`p ~# q` on `x :~=: y`).

## POPL 2006 moral contract

Haskell permits non-termination and strictness observation (`seq undefined ()` versus `seq (\x -> undefined) ()`). Observational equality in `dependent-ott` follows the fast-and-loose moral reasoning contract of Danielsson, Hughes, Jansson, and Gibbons (*Fast and Loose Reasoning is Morally Correct*, POPL 2006):

- Observational function equality `(f :: a %U -> b) :~=: g` asserts pointwise agreement on total, finite inputs (`foreach (x :: a) -> (f x :~=: g x)`).
- It abstracts over `seq` observation of `undefined` versus `\x -> undefined`.
- Both the `typeEvalPlugin` (`tec_lookup_totality`) and the `tcPlugin` (`totalityInfo`) check GHC totality metadata (`GHC.Types.Totality`) on every function referenced in reduced or transported terms before emitting a `UnivCo (PluginProv "dependent-ott-...")` coercion:
  - Functions with `VerdictNotTotal` are always rejected.
  - Under the default `moral` policy, `VerdictTotal` and `TotalityUnchecked` (allowing standard `Prelude` functions like `not`, `(.)`, and `id`) are accepted.
  - Under `-fplugin-opt=Dependent.Plugin.OTT:strict-total`, every imported function referenced in a reduced or transported term must carry `VerdictTotal` (compile defining modules with `-fwrite-totality`, or use the certified combinators re-exported from `Dependent.OTT`).

## Plugin options

Pass options with `-fplugin-opt=Dependent.Plugin.OTT:<opt>`:

- `moral` (default): reject `VerdictNotTotal` functions; accept `VerdictTotal` and `TotalityUnchecked`.
- `strict-total`: require `VerdictTotal` on all imported function symbols in reduced or transported terms.
- `allow-assuming`: permit `VerdictTotalAssuming` (functions relying on `TERMINATING` pragmas).
- `trace`: print `typeEvalPlugin` rewrites, totality checks, and discharged constraints to `stderr`.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
