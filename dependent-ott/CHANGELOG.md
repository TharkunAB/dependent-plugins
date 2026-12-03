# Revision history for dependent-ott

## 0.2.2.0 -- 2026-12-03

* Support the updated GHC totality metadata. Accept `VerdictTotal` with
  either built-in or plugin provenance.
* Reject `VerdictUnknown` in `strict-total` mode. With `trace`, the plugin
  reports why GHC could not verify totality. The default `moral` mode
  accepts `VerdictUnknown`. Both policies still reject `VerdictNotTotal`.

## 0.2.1.0 -- 2026-12-02

* Remove unsound definitional regularity for open type variables in `Coe`
  (`Coe p x ==> x` now reduces only for canonical ground types such as `Bool`,
  `Nat`, `()`, `Ordering`, `Void`, and nullary algebraic types; added negative
  control `badNoOpenRegularity`).
* Deeply force structural proof representations (nested tuples and inner
  `(:~=:)` witnesses) inside `ObsCoe` and `ObsTransport` before casting,
  preventing segfaults on nested divergent fake proofs such as
  `MkObsEq (undefined, undefined) :: (Int, Bool) :~=: (Bool, Int)`.
* Broaden `SProp`-like proof irrelevance (`isObsPropKind`) across the closed
  observational-proposition fragment (`x :~=: y`, `ObsEqRep a x y`, `()`,
  `Void`, tuples of `ObsProp`, and functions/`foreach` returning `ObsProp`).
* Document exact divergences from kernel `TT^obs` / OTT in `README.md`.

## 0.2.0.0 -- 2026-12-02

* Remove Nuprl/ETT equality reflection completely: delete `ObsEqGiven` and
  `withObsEq`, and never reflect `x :~=: y` into GHC's judgmental equality
  `~#` or `(:~:)`.
* Restrict `Dependent.Plugin.OTT`'s `tcPlugin` to `SProp`-style proof
  irrelevance (`ObsUip` and bare `p ~# q` strictly on `x :~=: y` proofs) and
  totality-gated explicit term-level `Representational` eliminators
  (`ObsCoe` / `coe` / `castObs` and `ObsTransport` / `substObs` / `substObsSym`).
* Add structural `Either` rules to `Coe` (`CoeEitherLeft`, `CoeEitherRight`),
  pure structural term coercions (`coePair`, `coeMaybe`, `coeList`,
  `coeEither`, `coeFun`), and heterogeneous observational equality (`HEq`,
  `heqRefl`, `cohHEq`).
* Add negative control tests proving `not . not :~: id`,
  `Prop (not . not) :~: Prop id`, and implicit transport without `substObs`
  are all rejected.

## 0.1.0.0 -- 2026-12-02

* Initial release of `dependent-ott` (`Dependent.OTT` and `Dependent.Plugin.OTT`).
