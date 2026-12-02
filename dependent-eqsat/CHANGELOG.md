# Revision history for dependent-eqsat

## 0.1.0.0 -- 2026-12-02

* Initial release of `Dependent.Plugin.EqSat`, `Dependent.EqSat`, and
  `Dependent.EqSat.HigherOrder`.
* Two-stage sorted equality saturation backed by `Data.CFTA.EGraph` and
  `Data.CFTA.EGraph.Proof`.
* Pure System FC coercion synthesis (`strict-fc`) for Givens and closed
  type-family axioms.
* Zero-`UnivCo` Core proof term synthesis for `EqSatProof` goals invoking
  in-scope `EqSatLaw` proofs (`eqSat`, `castEqSat`, `eqSatCast`, `usingEqSat`).
* Binder-aware higher-order equality solving backed by
  `Data.CFTA.SlottedEGraph`.
