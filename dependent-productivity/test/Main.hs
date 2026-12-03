module Main (main) where

import Control.Exception (bracket)
import Control.Monad (forM_, unless)
import Data.List (find, isInfixOf, isPrefixOf, isSuffixOf, stripPrefix)
import Data.Maybe (fromMaybe)
import System.Directory (
    createDirectory,
    doesFileExist,
    getTemporaryDirectory,
    removeDirectoryRecursive,
    removeFile,
 )
import System.Environment (getEnvironment, getExecutablePath, lookupEnv)
import System.Exit (ExitCode (..), die)
import System.FilePath (takeDirectory, (</>))
import System.IO (hClose, openTempFile)
import System.Process (CreateProcess (env), proc, readCreateProcessWithExitCode)

-- | Load the registered plugin in a fresh compiler process for each request.
main :: IO ()
main = do
    ghc <- fromMaybe "ghc" <$> lookupEnv "GHC_UNDER_TEST"
    cleanEnv <- filter ((`notElem` ["GHC_ENVIRONMENT", "GHC_PACKAGE_PATH"]) . fst) <$> getEnvironment
    let run args = readCreateProcessWithExitCode ((proc ghc args){env = Just cleanEnv}) ""
    (versionCode, versionOut, versionErr) <- run ["--numeric-version"]
    require "compiler version" (versionCode == ExitSuccess) versionErr
    packageDb <- getExecutablePath >>= findPackageDb ("ghc-" ++ takeWhile (/= '\n') versionOut) . takeDirectory
    bracket makeOutputDir removeDirectoryRecursive $ \output ->
        forM_ ["0", "2"] $ \opt -> do
            let optDir = output </> ("O" ++ opt)
                fixture = "GuardedProductivity"
                ghcFlags =
                    ["-O" ++ opt, "-outputdir", optDir, "-package-env", "-", "-no-user-package-db", "-package-db", packageDb]
                        ++ ["-plugin-package", "dependent-productivity", "-fplugin=Dependent.Plugin.Productivity"]
                        ++ ["-Wall", "-Werror", "-dcore-lint", "-dstg-lint", "-fforce-recomp", "-v0"]
                compile name requests flags =
                    run (ghcFlags ++ map pluginOpt requests ++ flags ++ ["-c", "test" </> name ++ ".hs"])
                expectRejection name request flags message = do
                    (code, out, err) <- compile name [request] flags
                    require ("-O" ++ opt ++ " " ++ request) (code /= ExitSuccess && message `isInfixOf` err) (out ++ err)
            createDirectory optDir
            let positive = ["whole:ones", "whole:alternating", "spine:badHead"]
            (code, stg, checked) <-
                compile fixture positive ["-fwrite-totality", "-ferase-total-proofs", "-ddump-stg-final", "-dsuppress-uniques"]
            require
                ("-O" ++ opt ++ " accepted requests")
                (code == ExitSuccess && all ((`isInfixOf` checked) . ("Productivity checked: " ++)) positive)
                (stg ++ checked)
            let proofBody = takeWhile (not . null) (dropWhile (not . isPrefixOf "GuardedProductivity.useProof ") (lines stg))
            require "STG retains the proof call" (any ("GuardedProductivity.prove " `isInfixOf`) proofBody) stg
            (ifaceCode, iface, ifaceErr) <- run ["--show-iface", optDir </> fixture ++ ".hi"]
            require "read provider interface" (ifaceCode == ExitSuccess) ifaceErr
            let expectVerdict name test =
                    require ("totality of " ++ name) (maybe False test (verdict name iface)) iface
            expectVerdict "ones" (== "unknown (no-decrease ones)")
            expectVerdict "eliminate" (== "total")
            expectVerdict "emptyWitness" (\v -> v == "unknown" || ("unknown (" `isPrefixOf` v && ")" `isSuffixOf` v))
            expectVerdict "prove" (== "total")
            expectVerdict "useProof" (== "unknown (calls-not-total ones)")
            forM_ ["whole:badHead", "spine:aliasCycle", "spine:strictTail", "spine:newtypeLoop", "spine:seqLoop", "spine:destructorLoop"] $ \request ->
                expectRejection fixture request [] ("Productivity could not be checked for " ++ request ++ ":")
            expectRejection fixture "whole:ones" ["-fno-code"] "Productivity checking requires object code generation"
            expectRejection
                "GuardedProductivityName"
                "whole:vanishedName"
                []
                "whole:vanishedName: source binding has no surviving Core definition"
            putStrLn ("-O" ++ opt ++ " productivity checks passed")
  where
    pluginOpt request = "-fplugin-opt=Dependent.Plugin.Productivity:" ++ request

-- | Read the totality entry beneath one declaration.
verdict :: String -> String -> Maybe String
verdict name iface = find (isPrefixOf prefix) body >>= stripPrefix prefix
  where
    prefix = "  Totality: "
    body = takeWhile (isPrefixOf " ") (drop 1 (dropWhile (not . isPrefixOf ("  " ++ name ++ " ::")) (lines iface)))

-- | Locate the package database relative to Cabal's build output.
findPackageDb :: FilePath -> FilePath -> IO FilePath
findPackageDb compiler dir = do
    let db = dir </> "packagedb" </> compiler
        parent = takeDirectory dir
    exists <- doesFileExist (db </> "package.cache")
    if exists
        then pure db
        else
            if parent == dir
                then die ("Cannot find the Cabal package database for " ++ compiler ++ "; set GHC_UNDER_TEST to the compiler passed to cabal test")
                else findPackageDb compiler parent

-- | Create a private output directory for this test process.
makeOutputDir :: IO FilePath
makeOutputDir = do
    temp <- getTemporaryDirectory
    (path, handle) <- openTempFile temp "dependent-productivity"
    hClose handle
    removeFile path
    createDirectory path
    pure path

-- | Report compiler output for a failed assertion.
require :: String -> Bool -> String -> IO ()
require label ok details = unless ok (die (label ++ " failed\n" ++ details))
