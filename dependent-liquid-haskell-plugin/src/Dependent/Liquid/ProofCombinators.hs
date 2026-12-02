{-# OPTIONS_GHC -fplugin=LiquidHaskell #-}

{- |
Module      : Dependent.Liquid.ProofCombinators
Description : Re-export of Liquid Haskell equational proof combinators
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Re-exports "Language.Haskell.Liquid.ProofCombinators" from @liquid-prelude@
so packages depending only on @dependent-liquid-haskell-plugin@ have access
to Liquid Haskell's equational reasoning combinators ('Proof', '(===)',
'(?)', '(***)', 'QED', 'trivial', 'impossible', and 'pleUnfold').
-}
module Dependent.Liquid.ProofCombinators (
    module Language.Haskell.Liquid.ProofCombinators,
) where

import Language.Haskell.Liquid.ProofCombinators
