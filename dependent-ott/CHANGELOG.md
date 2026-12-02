# Revision history for dependent-ott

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
