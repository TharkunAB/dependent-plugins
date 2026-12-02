# dependent-xtt

`dependent-xtt` is an Exact Type Theory (XTT) path library (`Dependent.XTT`) and companion GHC plugin (`Dependent.Plugin.XTT`) for Dependent Haskell (`-XDependentTypes`).

It follows the exact cubical equality architecture of Sterling, Angiuli, and Gratzer (*Cubical Syntax for Reflection-Free Extensional Equality*, FSCD 2019 / JFP 2022), implemented via GHC's `typeEvalPlugin` and `tcPlugin` hooks.

## Primer: What is XTT?

GHC's built-in equality `(:~:)` is intensional (syntactic): `not . not` and `id` agree on every `Bool`, but GHC cannot prove `(not . not) :~: id` with `Refl`.

Exact Type Theory (XTT) uses **cubical syntax** together with **exactness (boundary-sensitive UIP)**:

- **Interval and paths:** an abstract interval `I` (`I0`, `I1`) models paths `x :~>: y` (and dependent paths `PathP l x y` over type lines `l`) as maps out of `I`.
- **Boundary equations:** evaluating a path at an endpoint computes directly (`PathAt p 'I0 :~: x`, `PathAt p 'I1 :~: y`).
- **Regular line coercion:** coercing along a type line from `r` to `r` computes to the identity (`CoeI l r r x :~: x`), even for open `l` and `r`.
- **Function extensionality:** `FunPath` makes `funExtPath` a constructor rather than an axiom.
- **Exactness (UIP):** any two paths with the *same* endpoints are equal (`pathUip`, `pathPUip`), eliminating higher coherence towers while still rejecting proofs between distinct endpoints.

In short, OTT computes equality by induction on **types** (`ObsEqRep`), whereas XTT computes equality via **interval endpoints and type lines** (`PathAt`, `CoeI`) and enforces UIP via boundary-sensitive exactness.

## Quick example

The primary homogeneous path type is the poly-kinded infix operator `(:~>:)`, which infers the carrier type automatically and works directly with standard `Prelude` functions:

```haskell
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.XTT #-}

module Example where

import Data.Type.Equality ((:~:) (Refl))
import Prelude (Bool (..), Int, id (..), not (..), (.) (..))
import Dependent.XTT (
    CoeI,
    EvalLine,
    I (..),
    PathAt,
    funExtPath,
    pathUip,
    substPath,
    substPathSym,
    type (:~>:) (..),
 )

notNotPath :: (not . not) :~>: id
notNotPath = funExtPath go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~>: id b
    go True = ReflPath
    go False = ReflPath

data Prop (f :: Bool -> Bool) = MkProp Int

transportProp :: Prop (not . not) -> Prop id
transportProp = substPath notNotPath

transportPropSym :: Prop id -> Prop (not . not)
transportPropSym = substPathSym notNotPath

boundary0 :: forall a (x :: a) (y :: a) (p :: x :~>: y). PathAt p 'I0 :~: x
boundary0 = Refl

coeReg :: forall l (r :: I) (x :: EvalLine l r). CoeI l r r x :~: x
coeReg = Refl

pairUip ::
    ('ReflPath :: '( 'True, 'False) :~>: '( 'True, 'False))
        :~: 'PairPath 'ReflPath 'ReflPath
pairUip = pathUip
```

## Architecture

- **`Dependent.XTT`**:
  - `I` (`I0`, `I1`): exact cubical interval with two endpoints.
  - `EvalLine`, `ConstL`, `PairL`, `MaybeL`, `ListL`, `FunL`, `EndpointsL`: first-class type lines `l : I -> Type`.
  - `type (:~>:) :: forall {a :: Type}. a -> a -> Type`: poly-kinded infix homogeneous path operator (also aliased as `Path` and explicit-carrier `PathOf`), with `ReflPath`, `FunPath` (definitional function extensionality `funExtPath`), `PairPath`, `JustPath`, `ConsPath`, `LeftPath`, `RightPath`, plus constructive `symPath`, `transPath`, `happlyPath`, and `fromEqPath`.
  - `PathP l x y`: dependent paths over a line `l` (`ReflPathP`, `FromPath`, `PairPathP`, `DiagPathP`).
  - `PathAt p i`, `PathPAt p i`, `CoeI l r r' x`: open type families reduced by `typeEvalPlugin`, with `PathAt` and `PathPAt` inferring carriers and endpoints from `p`.
  - `PathGiven`, `withPath`, `PathTransport`, `substPath`, `substPathSym`, `castPath`, `XttCoe`, `coePath`, `PathUip`, `pathUip`, `PathPUip`, `pathPUip` — all with inferred kind/type arguments.
- **`Dependent.Plugin.XTT`**:
  - **`typeEvalPlugin`**: evaluates `PathAt` and `PathPAt` boundary equations (`@ 'I0`, `@ 'I1`, constant `'ReflPath` / `'ReflPathP`, `'FromPath`, `'PairPath` / `'PairPathP`), `CoeI` regularity (`CoeI l r r x ==> x`), and structural `CoeI` on `ConstL`, `PairL`, `MaybeL`, and `ListL`.
  - **`tcPlugin`**: discharges boundary-sensitive exactness / UIP (`PathUip`, `PathPUip`, and bare `p ~# q` between same-endpoint paths), path transport (`PathTransport`, bare `p x ~# p y`), and term-level line coercion (`XttCoe`).

## Comparison with `dependent-ott`

| Aspect | `dependent-ott` (OTT) | `dependent-xtt` (XTT) |
| --- | --- | --- |
| Primary infix operator | `x :~=: y` (`ObsEq` alias) | `x :~>: y` (`Path` alias) |
| Core equality | Type-directed structural `ObsEqRep` (`newtype` wrapper `(:~=:)` ) | Cubical interval `I` + `(:~>:)` / `PathP` with boundary evaluation |
| Function extensionality | `ObsEqRep (a %U -> b) f g = foreach (x :: a) -> (f x :~=: g x)` | `FunPath :: (foreach (x :: a) -> f x :~>: g x) -> (f :~>: g)` |
| Type-level `typeEvalPlugin` | User-ADT `ObsEqRep`, `ObsEqRep Type`, `Coe p x` regularity & structural rules | `PathAt p i` / `PathPAt p i` boundary equations, `CoeI` regularity & line rules |
| Uniqueness of proofs | Proof irrelevance on `x :~=: y` (`obsUip`) | Boundary-sensitive exactness on `(:~>:)` / `PathP` (`pathUip`, `pathPUip`, bare `p ~# q`) |
| Soundness contract | POPL 2006 moral contract (`VerdictTotal` totality gate) | POPL 2006 moral contract (`VerdictTotal` totality gate) |

## POPL 2006 moral contract

Haskell permits non-termination and strictness observation (`seq undefined ()` versus `seq (\x -> undefined) ()`). Path equality and exactness in `dependent-xtt` follow the fast-and-loose moral reasoning contract of Danielsson, Hughes, Jansson, and Gibbons (*Fast and Loose Reasoning is Morally Correct*, POPL 2006):

- Function paths `FunPath` assert pointwise agreement on total, finite inputs (`foreach (x :: a) -> (f x :~>: g x)`).
- They abstract over `seq` observation of `undefined` versus `\x -> undefined`.
- Both the `typeEvalPlugin` (`tec_lookup_totality`) and the `tcPlugin` (`totalityInfo`) check GHC totality metadata (`GHC.Types.Totality`) on every function referenced in reduced or transported terms before emitting a `UnivCo (PluginProv "dependent-xtt-...")` coercion:
  - Functions with `VerdictNotTotal` are always rejected.
  - Under the default `moral` policy, `VerdictTotal` and `TotalityUnchecked` (allowing standard `Prelude` functions like `not`, `(.)`, and `id`) are accepted.
  - Under `-fplugin-opt=Dependent.Plugin.XTT:strict-total`, every imported function referenced in a reduced or transported term must carry `VerdictTotal` (compile defining modules with `-fwrite-totality`, or use the certified combinators re-exported from `Dependent.XTT`).

## Plugin options

Pass options with `-fplugin-opt=Dependent.Plugin.XTT:<opt>`:

- `moral` (default): reject `VerdictNotTotal` functions; accept `VerdictTotal` and `TotalityUnchecked`.
- `strict-total`: require `VerdictTotal` on all imported function symbols in reduced or transported terms.
- `allow-assuming`: permit `VerdictTotalAssuming` (functions relying on `TERMINATING` pragmas).
- `trace`: print `typeEvalPlugin` rewrites, totality checks, and discharged constraints to `stderr`.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
