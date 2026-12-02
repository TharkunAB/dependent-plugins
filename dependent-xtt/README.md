# dependent-xtt

`dependent-xtt` is a **reflection-free** Exact Type Theory (XTT) path library (`Dependent.XTT`) and companion GHC plugin (`Dependent.Plugin.XTT`) for Dependent Haskell (`-XDependentTypes`).

It follows Sterling, Angiuli, and Gratzer (*Cubical Syntax for Reflection-Free Extensional Equality*, FSCD 2019 / JFP 2022), implemented via GHC's `typeEvalPlugin` and `tcPlugin` hooks.

## Reflection-free design (not Nuprl/ETT)

XTT is explicitly designed for **reflection-free** extensional equality (preserving decidable typechecking, unlike Nuprl/ETT's equality reflection rule). `dependent-xtt` enforces this strictly:

- Constructing `notNotPath :: (not . not) :~>: id` **never** makes `(not . not) ~# id` or `Prop (not . not) ~# Prop id` hold judgmentally in GHC.
- Both `Refl :: (not . not) :~: id` and `Refl :: Prop (not . not) :~: Prop id` are rejected, and returning a `Prop (not . not)` directly as a `Prop id` is rejected.
- Transport and coercion are always **explicit** term-level eliminators (`substPath notNotPath px`, `substPathSym notNotPath py`, `castPath eq x`, `coeEndpoints eq x`, `coePath`, or pure structural `coeConst`/`coePairL`/`coeMaybeL`/`coeListL`/`coeFunL`).
- `Dependent.Plugin.XTT`'s `tcPlugin` emits `Nominal` `~#` coercions **only** for boundary-sensitive exactness / UIP (`PathUip`, `PathPUip`, and bare `p ~# q` strictly when `p` and `q` share identical path type and endpoints). Explicit eliminators (`PathTransport`, `PathCast`, `XttCoe`) return strict term-level functions implemented via `Representational` casts (or identity on reflexive regularity) — never `:~:` or `~#`.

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

-- Explicit reflection-free transport (Prop (not . not) and Prop id stay distinct)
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
  - Pure structural line coercions (`coeConst`, `coePairL`, `coeMaybeL`, `coeListL`, `coeFunL`) and explicit reflection-free eliminators (`substPath`, `substPathSym`, `castPath`, `coeEndpoints`, `coePath`, `pathUip`, `pathPUip`).
- **`Dependent.Plugin.XTT`**:
  - **`typeEvalPlugin`**: evaluates `PathAt` and `PathPAt` boundary equations (`@ 'I0`, `@ 'I1`, constant `'ReflPath` / `'ReflPathP`, `'FromPath`, `'PairPath` / `'PairPathP`), `CoeI` regularity (`CoeI l r r x ==> x`), and structural `CoeI` on `ConstL`, `PairL`, `MaybeL`, and `ListL`.
  - **`tcPlugin`**: discharges boundary-sensitive exactness / UIP (`PathUip`, `PathPUip`, and bare `p ~# q` strictly between same-endpoint paths) and totality-gated explicit term-level `Representational` eliminators (`PathTransport`, `PathCast`, `XttCoe`).

## Comparison with `dependent-ott`

| Aspect | `dependent-ott` (OTT) | `dependent-xtt` (XTT) |
| --- | --- | --- |
| Primary infix operator | `x :~=: y` (`ObsEq` alias) | `x :~>: y` (`Path` alias) |
| Equality reflection | **None** (strictly reflection-free) | **None** (strictly reflection-free) |
| Core equality | Type-directed structural `ObsEqRep` (`newtype` wrapper `(:~=:)` ) | Cubical interval `I` + `(:~>:)` / `PathP` with boundary evaluation |
| Function extensionality | `ObsEqRep (a %U -> b) f g = foreach (x :: a) -> (f x :~=: g x)` | `FunPath :: (foreach (x :: a) -> f x :~>: g x) -> (f :~>: g)` |
| Type-level `typeEvalPlugin` | User-ADT `ObsEqRep`, `ObsEqRep Type`, `Coe p x` regularity & structural rules | `PathAt p i` / `PathPAt p i` boundary equations, `CoeI` regularity & line rules |
| Uniqueness of proofs | `SProp` proof irrelevance on `x :~=: y` (`obsUip`) | Boundary-sensitive exactness on `(:~>:)` / `PathP` (`pathUip`, `pathPUip`, bare `p ~# q`) |
| Soundness contract | POPL 2006 moral contract (`VerdictTotal` totality gate) | POPL 2006 moral contract (`VerdictTotal` totality gate) |

## POPL 2006 moral contract

Haskell permits non-termination and strictness observation (`seq undefined ()` versus `seq (\x -> undefined) ()`). Path equality and exactness in `dependent-xtt` follow the fast-and-loose moral reasoning contract of Danielsson, Hughes, Jansson, and Gibbons (*Fast and Loose Reasoning is Morally Correct*, POPL 2006):

- Function paths `FunPath` assert pointwise agreement on total, finite inputs (`foreach (x :: a) -> (f x :~>: g x)`).
- They abstract over `seq` observation of `undefined` versus `\x -> undefined`.
- Both the `typeEvalPlugin` (`tec_lookup_totality`) and the `tcPlugin` (`totalityInfo`) check GHC totality metadata (`GHC.Types.Totality`) on every function referenced in reduced or transported terms before discharging any rewrite, exactness coercion, or term-level eliminator:
  - Functions with `VerdictNotTotal` are always rejected.
  - Under the default `moral` policy, `VerdictTotal` and `TotalityUnchecked` (allowing standard `Prelude` functions like `not`, `(.)`, and `id`) are accepted.
  - Under `-fplugin-opt=Dependent.Plugin.XTT:strict-total`, every imported function referenced in a reduced or transported term must carry `VerdictTotal` (compile defining modules with `-fwrite-totality`, or use the certified combinators re-exported from `Dependent.XTT`).
- Term-level eliminators (`substPath`, `substPathSym`, `castPath`, `coeEndpoints`) force the path witness to WHNF before casting, so passing a divergent fake path diverges rather than coercing silently.

## Plugin options

Pass options with `-fplugin-opt=Dependent.Plugin.XTT:<opt>`:

- `moral` (default): reject `VerdictNotTotal` functions; accept `VerdictTotal` and `TotalityUnchecked`.
- `strict-total`: require `VerdictTotal` on all imported function symbols in reduced or transported terms.
- `allow-assuming`: permit `VerdictTotalAssuming` (functions relying on `TERMINATING` pragmas).
- `trace`: print `typeEvalPlugin` rewrites, totality checks, and discharged constraints to `stderr`.

## License

BSD-3-Clause. See [LICENSE](LICENSE).
