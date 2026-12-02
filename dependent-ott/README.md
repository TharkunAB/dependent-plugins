# dependent-ott

`dependent-ott` is an Observational Type Theory (OTT) library (`Dependent.OTT`) and companion GHC plugin (`Dependent.Plugin.OTT`) for Dependent Haskell (`-XDependentTypes`).

It follows the observational equality architecture of Altenkirch, McBride, and Swierstra (2007) and Pujet and Tabareau (2022), implemented via GHC's `typeEvalPlugin` and `tcPlugin` hooks.

## Architecture

- **`Dependent.OTT`**:
  - `ObsEqRep (a :: Type) (x :: a) (y :: a) :: Type`: open type family computed by structural induction on the type `a`. Function equality is extensional: `ObsEqRep (a %U -> b) f g = foreach (x :: a) -> ObsEq b (f x) (g x)`.
  - `newtype ObsEq a x y = MkObsEq { unObsEq :: ObsEqRep a x y }`: injective, zero-cost wrapper around `ObsEqRep`.
  - `funext` and `happly`: definitional function extensionality and pointwise application.
  - `Coe`, `CoeFst`, `CoeSnd`, `CoeMaybeElem`, `CoeListElem`: type-level OTT coercion computation families.
  - `HasObsEq`, `ObsIso`, `cohRefl`, `withObsEq`, `coe`, `substObs`, `castObs`, `obsUip`.
- **`Dependent.Plugin.OTT`**:
  - **`typeEvalPlugin`**: reduces stuck `ObsEqRep` on arbitrary user algebraic datatypes (same constructor -> tuple of field `ObsEq`s; distinct constructors -> `Void`), reduces `ObsEqRep Type` structurally, and evaluates `Coe` regularity (`Coe a a p x ==> x`) and structural coercion on pairs, `Maybe`, and lists.
  - **`tcPlugin`**: discharges `ObsTransport`, `ObsCoe`, `ObsUip`, bare transport (`p x ~# p y`), and bare UIP (`p ~# q` on `ObsEq a x y`).

## POPL 2006 moral contract

Haskell permits non-termination and strictness observation (`seq undefined ()` versus `seq (\x -> undefined) ()`). Observational equality in `dependent-ott` follows the fast-and-loose moral reasoning contract of Danielsson, Hughes, Jansson, and Gibbons (*Fast and Loose Reasoning is Morally Correct*, POPL 2006):

- Observational function equality `ObsEq (a %U -> b) f g` asserts pointwise agreement on total, finite inputs (`foreach (x :: a) -> ObsEq b (f x) (g x)`).
- It abstracts over `seq` observation of `undefined` versus `\x -> undefined`.
- Both the `typeEvalPlugin` (`tec_lookup_totality`) and the `tcPlugin` (`totalityInfo`) check GHC totality metadata (`GHC.Types.Totality`) on every function referenced in reduced or transported terms before emitting a `UnivCo (PluginProv "dependent-ott-...")` coercion:
  - Functions with `VerdictNotTotal` are always rejected.
  - Under the default `moral` policy, `VerdictTotal` and `TotalityUnchecked` (for `base` primitives and same-module definitions whose totality runs after typechecking) are accepted.
  - Under `-fplugin-opt=Dependent.Plugin.OTT:strict-total`, every imported function referenced in a reduced or transported term must carry `VerdictTotal` (compile defining modules with `-fwrite-totality`).

## Quick example

```haskell
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT #-}

module Example where

import GHC.Matchability (U)
import Prelude (Bool (..), Int)
import Dependent.OTT (ObsEq (..), ObsIso (..), funext, id (..), not (..), substObs, withObsEq, (.) (..))

notNotEqId :: ObsEq (Bool %U -> Bool) (not . not) id
notNotEqId = funext go
  where
    go :: foreach (b :: Bool) -> ObsEq Bool ((not . not) b) (id b)
    go True = MkObsEq ()
    go False = MkObsEq ()

notSelfIso :: ObsIso Bool Bool
notSelfIso = MkObsIso not not notNotEqId notNotEqId

data Prop (f :: Bool %U -> Bool) = MkProp Int

transportProp :: Prop (not . not) -> Prop id
transportProp px = withObsEq notNotEqId (substObs @(Bool %U -> Bool) @Prop @(not . not) @id px)
```

## Plugin options

Pass options with `-fplugin-opt=Dependent.Plugin.OTT:<opt>`:

- `moral` (default): reject `VerdictNotTotal` functions; accept `VerdictTotal` and `TotalityUnchecked`.
- `strict-total`: require `VerdictTotal` on all imported function symbols in reduced or transported terms.
- `allow-assuming`: permit `VerdictTotalAssuming` (functions relying on `TERMINATING` pragmas).
- `trace`: print `typeEvalPlugin` rewrites, totality checks, and discharged constraints to `stderr`.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
