# Revision history for dependent-proof-search

## 0.1.1.0 -- 2026-12-02

* Update `ClassAppTy` traversal and `holeFitHeadKey` (`ExprHoleFit`) in
  `Dependent.Plugin.ProofSearch` for GHC 10.1 (`ClassAppTy [Type]` and
  compound expression hole fits).
* Consolidate package into the `TharkunAB/dependent-plugins` monorepo.

## 0.1.0.0 -- 2026-11-25

* Initial release of `Dependent.Plugin.ProofSearch`: configurable bounded
  backward-chaining proof synthesis and congruence/transitivity subgoal
  refinement hole-fit plugin for Dependent Haskell (`-XDependentTypes`).
