# Revision history for dependent-refined

## 0.1.0.0 -- 2026-12-02

* Initial prototype: native Liquid Types library (`Dependent.Refined`) and
  four-layer GHC plugin (`Dependent.Plugin.Refined`) combining a pure
  `typeEvalPlugin`, a Z3 SMT + `SourceTable`/`VerdictTotal` PLE `tcPlugin`,
  and a read-only `installCoreToDos` Core CHC / Z3 Spacer pass.
