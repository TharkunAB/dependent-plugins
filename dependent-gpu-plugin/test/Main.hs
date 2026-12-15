{- |
Module      : Main
Description : End-to-end positive and negative tests for Dependent.Plugin.GoI
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Verifies bit-exact parity of ordinary Dependent Haskell @%L@ functions
compiled by "Dependent.Plugin.GoI" across CPU and available native backends
(AVX-512, CUDA, WebGPU), plus compile-time rejection of partial, incomplete,
and pure-mode-violating fixtures via @GHC_UNDER_TEST@.
-}
module Main (main) where

import Control.Monad (forM_)
import Data.GPU.Runtime.Native (Backend (..), supportedBackends)
import Data.List (isInfixOf)
import Dependent.GoI (GoIBackend (..))
import GoIPluginTests (runPluginParitySuite)
import System.Directory (createDirectoryIfMissing, doesFileExist, getTemporaryDirectory, removePathForcibly)
import System.Environment (lookupEnv)
import System.Exit (ExitCode (..), exitFailure)
import System.FilePath ((</>))
import System.Process (readProcessWithExitCode)

checkNegativeFixture :: FilePath -> [String] -> FilePath -> String -> FilePath -> String -> IO ()
checkNegativeFixture ghcPath pkgArgs outDir label fixturePath expectSubstr = do
    let args =
            pkgArgs
                ++ [ "-c"
                   , "-O0"
                   , "-outputdir"
                   , outDir
                   , "-package"
                   , "dependent-gpu-plugin"
                   , "-package"
                   , "dependent-gpu"
                   , "-package"
                   , "dependent-base"
                   , fixturePath
                   ]
    (ec, out, err) <- readProcessWithExitCode ghcPath args ""
    let combined = out ++ "\n" ++ err
    case ec of
        ExitSuccess -> do
            putStrLn ("  FAIL: negative fixture " ++ label ++ " unexpectedly compiled!")
            exitFailure
        ExitFailure _ ->
            if expectSubstr `isInfixOf` combined
                then putStrLn ("  PASS: negative fixture " ++ label ++ " rejected at compile time (" ++ expectSubstr ++ ")")
                else do
                    putStrLn ("  FAIL: negative fixture " ++ label ++ " failed without expected message '" ++ expectSubstr ++ "'")
                    putStrLn combined
                    exitFailure

main :: IO ()
main = do
    putStrLn "=== Positive End-to-End Dependent.Plugin.GoI Parity Tests ==="
    runPluginParitySuite "Pure CPU" CPU

    mSel <- lookupEnv "DEPENDENT_GPU_BACKEND"
    let backendsToRun = case mSel of
            Just "cuda" -> filter (== BackendCUDA) supportedBackends
            Just "avx512" -> filter (== BackendAVX512) supportedBackends
            Just "wgsl" -> filter (== BackendWGSL) supportedBackends
            Just "none" -> []
            _ -> supportedBackends
    forM_ backendsToRun $ \bk ->
        case bk of
            BackendCUDA -> runPluginParitySuite "Live CUDA" CUDA
            BackendAVX512 -> runPluginParitySuite "Live AVX512" AVX512
            BackendWGSL -> runPluginParitySuite "Live WebGPU" WebGPU

    -- Compile-time negative rejection tests when GHC_UNDER_TEST + GHC_PACKAGE_DB_ARGS are provided.
    mGhc <- lookupEnv "GHC_UNDER_TEST"
    case mGhc of
        Nothing -> putStrLn "  (GHC_UNDER_TEST unset; skipping subprocess compile-time negative fixture checks)"
        Just ghcPath -> do
            putStrLn "=== Compile-Time Negative Rejection Tests ==="
            mPkgEnv <- lookupEnv "GHC_PLUGIN_TEST_ARGS"
            let pkgArgs = maybe [] words mPkgEnv
            let fixDir = "test" </> "fixtures"
            exists <- doesFileExist (fixDir </> "NegPartial.hs")
            let baseDir = if exists then fixDir else "dependent-gpu-plugin" </> "test" </> "fixtures"
            tmpBase <- getTemporaryDirectory
            let outDir = tmpBase </> "dependent-gpu-plugin-neg-out"
            createDirectoryIfMissing True outDir
            checkNegativeFixture ghcPath pkgArgs outDir "NegPartial (error)" (baseDir </> "NegPartial.hs") "partial or impure operation rejected at compile time"
            checkNegativeFixture ghcPath pkgArgs outDir "NegIncomplete (non-exhaustive case)" (baseDir </> "NegIncomplete.hs") "rejected at compile time"
            checkNegativeFixture ghcPath pkgArgs outDir "NegPurePrimop (Word32 under :pure)" (baseDir </> "NegPurePrimop.hs") "pure mode"
            removePathForcibly outDir

    putStrLn "ALL dependent-gpu-plugin tests PASSED."
