# Revision history for dependent-xtt

## 0.2.2.0 -- 2026-12-03

* Support GHC interface version 84. Accept totality proofs from GHC and its
  totality plugins. Reject unknown verdicts under `strict-total` and accept
  them under `moral`, which continues to reject `VerdictNotTotal`.

## 0.2.1.0 -- 2026-12-02

* Add recursive structural path forcing (`forcePath`) and call it inside
  `PathTransport` and `PathCast` eliminators before casting, preventing
  segfaults on nested divergent fake paths such as
  `PairPath (error "boom1") (error "boom2")`, `JustPath (error ...)`, and
  `ConsPath ...`.
* Add experimental prototype notice and document exact architectural
  divergences from kernel cubical XTT in `README.md`.

## 0.2.0.0 -- 2026-12-02

* Remove Nuprl/ETT equality reflection completely: delete `PathGiven` and
  `withPath`, and never reflect `x :~>: y` into GHC's judgmental equality
  `~#` or `(:~:)`.
* Restrict `Dependent.Plugin.XTT`'s `tcPlugin` to boundary-sensitive exactness
  / UIP (`PathUip`, `PathPUip`, and bare `p ~# q` strictly on same-endpoint
  paths) and totality-gated explicit term-level `Representational` eliminators
  (`PathTransport` / `substPath` / `substPathSym`, `PathCast` / `castPath` /
  `coeEndpoints`, and `XttCoe` / `coePath`).
* Add pure structural term-level line coercions (`coeConst`, `coePairL`,
  `coeMaybeL`, `coeListL`, `coeFunL`).
* Add negative control tests proving `not . not :~: id`,
  `Prop (not . not) :~: Prop id`, and implicit transport without `substPath`
  are all rejected.

## 0.1.0.0 -- 2026-12-02

* Initial release of `dependent-xtt` (`Dependent.XTT` and `Dependent.Plugin.XTT`).
