# Revision history for dependent-liquid-haskell-plugin

## 0.1.0.0 -- 2026-11-27

* Initial release on top of `liquidhaskell-boot`, `liquidhaskell`, `liquid-prelude`, and `liquid-fixpoint` for `ghc-10.1` (`dependent-haskell`).
* Add `Dependent.Plugin.Liquid` combining a `TcPlugin` solver stage with `LiquidHaskellBoot` verification in `typeCheckResultAction`.
* Add `Dependent.Liquid` combinators: `liquid`, `liquidRefl`, `checkLiquid`, `byLiquid`, `checkByLiquid`, `liquidAssume`, `Refined` (`refine`, `checkRefine`, `refineBy`, `unrefine`, `withRefined`), `(&:)`, `castLiquid`, and `usingLiquid`.
* Re-export `Language.Haskell.Liquid.ProofCombinators` from `Dependent.Liquid.ProofCombinators` and re-export boot `_LHAssumptions` modules so downstream packages need only depend on `dependent-liquid-haskell-plugin`.
