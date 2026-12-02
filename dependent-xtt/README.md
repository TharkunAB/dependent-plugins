# dependent-xtt

`dependent-xtt` is an Exact Type Theory (XTT) path library (`Dependent.XTT`) and companion GHC plugin (`Dependent.Plugin.XTT`) for Dependent Haskell (`-XDependentTypes`).

It follows the exact cubical equality architecture of Sterling, Angiuli, and Gratzer (*Cubical Syntax for Reflection-Free Extensional Equality*, FSCD 2019 / JFP 2022), implemented via GHC's `typeEvalPlugin` and `tcPlugin` hooks.

## Architecture

- **`Dependent.XTT`**:
  - `I` (`I0`, `I1`): exact cubical interval with two endpoints.
  - `EvalLine`, `ConstL`, `PairL`, `MaybeL`, `ListL`, `FunL`, `EndpointsL`: first-class type lines `l : I -> Type`.
  - `Path a x y`: homogeneous paths with `ReflPath`, `FunPath` (definitional function extensionality `funExtPath`), `PairPath`, `JustPath`, `ConsPath`, `LeftPath`, `RightPath`, plus constructive `symPath`, `transPath`, `happlyPath`, and `fromEqPath`.
  - `PathP l x y`: dependent paths over a line `l` (`ReflPathP`, `FromPath`, `PairPathP`, `DiagPathP`).
  - `PathAt`, `PathPAt`, `CoeI`: open type families reduced by `typeEvalPlugin`.
  - `PathGiven`, `withPath`, `PathTransport`, `substPath`, `castPath`, `XttCoe`, `coePath`, `PathUip`, `pathUip`, `PathPUip`, `pathPUip`.
- **`Dependent.Plugin.XTT`**:
  - **`typeEvalPlugin`**: evaluates `PathAt` and `PathPAt` boundary equations (`@ 'I0`, `@ 'I1`, constant `'ReflPath` / `'ReflPathP`, `'FromPath`, `'PairPath` / `'PairPathP`), `CoeI` regularity (`CoeI l r r x ==> x`), and structural `CoeI` on `ConstL`, `PairL`, `MaybeL`, and `ListL`.
  - **`tcPlugin`**: discharges boundary-sensitive exactness / UIP (`PathUip`, `PathPUip`, and bare `p ~# q` between same-endpoint paths), path transport (`PathTransport`, bare `p x ~# p y`), and term-level line coercion (`XttCoe`).

## Comparison with `dependent-ott`

| Aspect | `dependent-ott` (OTT) | `dependent-xtt` (XTT) |
| --- | --- | --- |
| Core equality | Type-directed structural `ObsEq` (`newtype` over `ObsEqRep`) | Cubical interval `I` + `Path` / `PathP` with boundary evaluation |
| Function extensionality | `ObsEqRep (a %U -> b) f g = foreach (x :: a) -> ObsEq b (f x) (g x)` | `FunPath :: (foreach (x :: a) -> Path b (f x) (g x)) -> Path (a %U -> b) f g` |
| Type-level `typeEvalPlugin` | User-ADT `ObsEqRep`, `ObsEqRep Type`, `Coe` regularity & structural rules | `PathAt` / `PathPAt` boundary equations, `CoeI` regularity & line rules |
| Uniqueness of proofs | Proof irrelevance on `ObsEq a x y` (`obsUip`) | Boundary-sensitive exactness on `Path` / `PathP` (`pathUip`, `pathPUip`, bare `p ~# q`) |
| Soundness contract | POPL 2006 moral contract (`VerdictTotal` totality gate) | POPL 2006 moral contract (`VerdictTotal` totality gate) |

## POPL 2006 moral contract

Haskell permits non-termination and strictness observation (`seq undefined ()` versus `seq (\x -> undefined) ()`). Path equality and exactness in `dependent-xtt` follow the fast-and-loose moral reasoning contract of Danielsson, Hughes, Jansson, and Gibbons (*Fast and Loose Reasoning is Morally Correct*, POPL 2006):

- Function paths `FunPath` assert pointwise agreement on total, finite inputs (`foreach (x :: a) -> Path b (f x) (g x)`).
- They abstract over `seq` observation of `undefined` versus `\x -> undefined`.
- Both the `typeEvalPlugin` (`tec_lookup_totality`) and the `tcPlugin` (`totalityInfo`) check GHC totality metadata (`GHC.Types.Totality`) on every function referenced in reduced or transported terms before emitting a `UnivCo (PluginProv "dependent-xtt-...")` coercion:
  - Functions with `VerdictNotTotal` are always rejected.
  - Under the default `moral` policy, `VerdictTotal` and `TotalityUnchecked` (for `base` primitives and same-module definitions whose totality runs after typechecking) are accepted.
  - Under `-fplugin-opt=Dependent.Plugin.XTT:strict-total`, every imported function referenced in a reduced or transported term must carry `VerdictTotal` (compile defining modules with `-fwrite-totality`).

## Quick example

```haskell
{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.XTT #-}

module Example where

import Data.Type.Equality ((:~:) (Refl))
import GHC.Matchability (U)
import Prelude (Bool (..), Int)
import Dependent.XTT (
    CoeI,
    I (..),
    Path (..),
    PathAt,
    funExtPath,
    id (..),
    not (..),
    pathUip,
    substPath,
    withPath,
    (.) (..),
 )

notNotPath :: Path (Bool %U -> Bool) (not . not) id
notNotPath = funExtPath go
  where
    go :: foreach (b :: Bool) -> Path Bool ((not . not) b) (id b)
    go True = ReflPath
    go False = ReflPath

boundary0 :: forall a (x :: a) (y :: a) (p :: Path a x y). PathAt a x y p 'I0 :~: x
boundary0 = Refl

coeReg :: forall l (r :: I) (x :: EvalLine l r). CoeI l r r x :~: x
coeReg = Refl

pairUip ::
    ('ReflPath :: Path (Bool, Bool) '( 'True, 'False) '( 'True, 'False))
        :~: ('PairPath 'ReflPath 'ReflPath :: Path (Bool, Bool) '( 'True, 'False) '( 'True, 'False))
pairUip = pathUip
```

## Plugin options

Pass options with `-fplugin-opt=Dependent.Plugin.XTT:<opt>`:

- `moral` (default): reject `VerdictNotTotal` functions; accept `VerdictTotal` and `TotalityUnchecked`.
- `strict-total`: require `VerdictTotal` on all imported function symbols in reduced or transported terms.
- `allow-assuming`: permit `VerdictTotalAssuming` (functions relying on `TERMINATING` pragmas).
- `trace`: print `typeEvalPlugin` rewrites, totality checks, and discharged constraints to `stderr`.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
