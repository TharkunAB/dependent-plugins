# Revision history for dependent-refined

## 0.2.0.0 -- 2026-12-03

* Read totality provenance and unknown verdicts from GHC's format-84 interfaces.
  The strict policy requires a proof. The moral policy accepts unknown verdicts.
* Use GHC's totality plugin hook to verify supported self-recursive Integer
  bindings with Z3. Export verified verdicts with plugin provenance so clients
  can use them for strict totality checks and proof erasure.
* Infer structural ranks for lists and recursive datatypes. Check recursive
  calls through a helper whose verified definition bounds its result size.
* Check countdowns over machine `Int` and `Natural`. Account for signed
  arithmetic overflow and require every `Natural` subtraction to be defined.

## 0.1.0.0 -- 2026-12-02

* Initial prototype: native Liquid Types library (`Dependent.Refined`) and
  four-layer GHC plugin (`Dependent.Plugin.Refined`) combining a pure
  `typeEvalPlugin`, a Z3 SMT + `SourceTable`/`VerdictTotal` PLE `tcPlugin`,
  and a read-only `installCoreToDos` Core CHC / Z3 Spacer pass.
