{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -fno-ignore-interface-pragmas #-}

module Main (main) where

import Data.Type.Equality ((:~:) (Refl))
import RefinedHelperProvider (N (..), branching, half, log2, proofForFour)
import System.Exit (exitFailure)

{-# TOTAL importedLog2 #-}
importedLog2 :: N -> N
importedLog2 Z = Z
importedLog2 (S n) = S (importedLog2 (half n))

main :: IO ()
main =
    let four = S (S (S (S Z)))
     in case (proofForFour, log2 four, importedLog2 four, branching [1, 2, 3, 4]) of
            (Refl, S (S Z), S (S Z), 7) -> putStrLn "Refined helper bounds passed"
            _ -> exitFailure
