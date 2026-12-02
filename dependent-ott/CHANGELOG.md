# Revision history for dependent-ott

## 0.1.0.0 -- 2026-12-02

* Initial spike of `Dependent.OTT` and `Dependent.Plugin.OTT`.
* Structural open type family `ObsEq` with definitional function
  extensionality (`funext`), `ObsIso`, `withObsEq`, `substObs`, `castObs`,
  and `obsUip`.
* Automatic `tcPluginRewrite` reduction for user-defined algebraic datatypes
  and `ObsEq Type`.
* Totality-gated `tcPluginSolve` transport and UIP under the POPL 2006
  fast-and-loose moral contract.
