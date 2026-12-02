{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE NoListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined -fplugin-opt=Dependent.Plugin.Refined:strict-total -fdefer-type-errors -Wno-deferred-type-errors #-}

-- | Negative control verifying @strict-total@ rejects @TotalityUnchecked@ imports.
module StrictTotalNegative (
    negUncheckedStrict,
) where

import Data.Type.Equality ((:~:))
import Dependent.Refined
import UncheckedDefs (uncheckedInc)

-- | Must FAIL under @strict-total@: 'uncheckedInc' has no recorded @VerdictTotal@.
negUncheckedStrict :: foreach (x :: Integer) -> (uncheckedInc x .>= x) :~: 'True
negUncheckedStrict _ = validProof
