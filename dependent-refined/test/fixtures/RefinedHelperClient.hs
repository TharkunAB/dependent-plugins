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
    case proofForFour of
        Refl
            | log2 (S (S (S (S Z)))) == S (S Z)
            , importedLog2 (S (S (S (S Z)))) == S (S Z)
            , branching [1, 2, 3, 4] == 7 ->
                putStrLn "Refined helper bounds passed"
        _ -> exitFailure
