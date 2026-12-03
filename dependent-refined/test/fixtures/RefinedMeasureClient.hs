{-# LANGUAGE DependentTypes #-}

module Main (main) where

import Data.Type.Equality ((:~:) (Refl))
import RefinedMeasureProvider (Fuel (..), Tree (..), forks, left, lexicographic, proofForFuel, right, weighted)
import System.Exit (exitFailure)

{-# TOTAL crossModule #-}
crossModule :: Fuel -> Integer
crossModule fuel = weighted fuel

useProof :: Bool
useProof = case proofForFuel of
    Refl -> True

main :: IO ()
main =
    if useProof
        && weighted (Heavy (Heavy Done)) == 3
        && lexicographic (Heavy Done) 2 == 8
        && lexicographic (Heavy Done) (-1) == 0
        && crossModule (Heavy Done) == 1
        && left (Heavy Done) == 2
        && right (Light Done) == 1
        && forks (Fork (Fork Leaf Leaf) (Fork Leaf Leaf)) == 3
        then putStrLn "Refined ADT measure checks passed"
        else exitFailure
