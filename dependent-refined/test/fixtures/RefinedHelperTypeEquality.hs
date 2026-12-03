{-# LANGUAGE DependentTypes #-}

-- A plugin totality verdict does not publish native source equations.
module RefinedHelperTypeEquality (D (..), four) where

import Data.Type.Equality ((:~:) (Refl))
import RefinedHelperProvider (N (..), log2 (..))

data D (n :: N) where
    MkD :: log2 n :~: S (S Z) -> D n

four :: D (S (S (S (S Z))))
four = MkD Refl
