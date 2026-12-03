{-# LANGUAGE DependentTypes #-}

module RefinedTotalityDiverges (reject) where

import Data.Type.Equality ((:~:))
import Dependent.Refined (validProof, (.<=))
import RefinedTotalityProvider (diverges)

reject :: foreach (n :: Integer) -> (diverges n .<= diverges n) :~: 'True
reject _ = validProof
