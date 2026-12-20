# Revision history for dependent-refined

## 0.2.1.1 -- 2026-12-20

* Build with GHC 10.1.20261220, which can select the modules whose rewrite
  rules count. The plugin still counts the rules of each module.

## 0.2.1.0 -- 2026-12-03

* Check constructor measures (`measure=Type/Ctor:base+w@idx/...`), structural
  ranks for lists and polymorphic recursive datatypes, and per-function ranking
  slots across mutually recursive SCCs.
* Check recursive calls through verified total helpers whose Core bodies prove
  non-increasing or strictly decreasing result bounds.
* Check countdowns over machine `Int` (with target signed overflow semantics)
  and `Natural` (requiring every subtraction to be defined).

## 0.2.0.0 -- 2026-12-03

* Read totality provenance and unknown verdicts from GHC's format-84 interfaces.
  The strict policy requires a proof. The moral policy accepts unknown verdicts.
* Use GHC's totality plugin hook to verify supported self-recursive Integer
  bindings with Z3. Export verified verdicts with plugin provenance so clients
  can use them for strict totality checks and proof erasure.

## 0.1.0.0 -- 2026-12-02

* Initial prototype: native Liquid Types library (`Dependent.Refined`) and
  four-layer GHC plugin (`Dependent.Plugin.Refined`) combining a pure
  `typeEvalPlugin`, a Z3 SMT + `SourceTable`/`VerdictTotal` PLE `tcPlugin`,
  and a read-only `installCoreToDos` Core CHC / Z3 Spacer pass.
