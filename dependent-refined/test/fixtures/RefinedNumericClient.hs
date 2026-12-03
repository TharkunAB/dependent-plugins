{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}

module Main (main) where

import Control.Exception (ArithException (Underflow), evaluate, try)
import Data.Type.Equality ((:~:) (Refl))
import Dependent.Refined (leInt, leNat, validProof)
import Numeric.Natural (Natural)
import RefinedNumericRanks (
    intCountdown,
    intProofForThree,
    naturalCountdown,
    naturalProofForThree,
    primitiveNaturalCountdown,
    unguardedNaturalSub,
    wrapAtMaxBound,
 )
import System.Exit (exitFailure)

{-# TOTAL importedInt #-}
importedInt :: Int -> Int
importedInt n = intCountdown n

{-# TOTAL importedNatural #-}
importedNatural :: Natural -> Natural
importedNatural n = naturalCountdown n

strictInt :: foreach (n :: Int) -> leInt (intCountdown n) (intCountdown n) :~: 'True
strictInt _ = validProof

strictNatural :: foreach (n :: Natural) -> leNat (naturalCountdown n) (naturalCountdown n) :~: 'True
strictNatural _ = validProof

useIntProof :: Bool
useIntProof = case intProofForThree of Refl -> True

useNaturalProof :: Bool
useNaturalProof = case naturalProofForThree of Refl -> True

main :: IO ()
main = do
    underflow <- try (evaluate (unguardedNaturalSub 0))
    case (strictInt 4, strictNatural 4, underflow) of
        (Refl, Refl, Left Underflow)
            | useIntProof && useNaturalProof
            , importedInt 8 == 8
            , importedInt minBound == 0
            , importedNatural 9 == 9
            , primitiveNaturalCountdown 10 == 10
            , wrapAtMaxBound (maxBound - 1) == 0
            , (maxBound :: Int) + 1 == minBound ->
                putStrLn "Refined numeric ranks passed"
        _ -> exitFailure
