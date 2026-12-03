{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}

module Main (main) where

import Data.Type.Equality ((:~:) (Refl))
import Dependent.Refined (validProof, (.<=))
import RefinedTotalityProvider (countdown, proofForFive)
import System.Exit (exitFailure)

{-# TOTAL crossModule #-}
crossModule :: Integer -> Integer
crossModule n = countdown n

strictProof :: foreach (n :: Integer) -> (countdown n .<= countdown n) :~: 'True
strictProof _ = validProof

useProof :: Bool
useProof = case proofForFive of
    Refl -> True

main :: IO ()
main =
    case strictProof 3 of
        Refl
            | useProof && crossModule 8 == 0 && crossModule (negate (10 ^ (40 :: Integer))) == 0 ->
                putStrLn "Refined totality and proof erasure passed"
        _ -> exitFailure
