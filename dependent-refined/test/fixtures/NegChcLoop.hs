{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined #-}

-- | Standalone negative fixture: buggy unannotated recursive loop that decrements
-- the accumulator while claiming @Integer :| (.>= 0)@. Must be rejected by the
-- Layer 4 Core CHC / Z3 Spacer pass BEFORE code generation.
module NegChcLoop (
    buggyLoop,
) where

import Dependent.Refined

buggyLoop ::
    foreach (n :: Integer) ->
    (Valid (n .>= 0)) =>
    Integer :| (.>= 0)
buggyLoop n =
    refineChc (go 0 n)
  where
    go acc k =
        if k <= 0
            then acc
            else go (acc - 1) (k - 1)
