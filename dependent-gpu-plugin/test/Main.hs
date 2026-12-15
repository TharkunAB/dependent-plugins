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
import Data.Char (isPrint, isSpace)
import Data.GPU.Runtime.Native (Backend (..), supportedBackends)
import Data.List (isInfixOf, isPrefixOf, isSuffixOf, nub)
import Dependent.GoI (GoIBackend (..))
import GoIPluginTests (runPluginParitySuite)
import System.Directory (
    createDirectoryIfMissing,
    doesDirectoryExist,
    doesFileExist,
    getTemporaryDirectory,
    listDirectory,
    removePathForcibly,
 )
import System.Environment (getEnvironment, getExecutablePath, lookupEnv)
import System.Exit (ExitCode (..), exitFailure)
import System.FilePath (takeDirectory, (</>))
import System.IO (IOMode (ReadMode), hGetContents', withBinaryFile)
import System.Process (CreateProcess (env), proc, readCreateProcessWithExitCode)

findBuildRoot :: FilePath -> IO (Maybe FilePath)
findBuildRoot dir = do
    ok <- doesFileExist (dir </> "cache" </> "plan.json")
    if ok
        then pure (Just dir)
        else
            let parent = takeDirectory dir
             in if parent == dir then pure Nothing else findBuildRoot parent

scanPathsInFile :: FilePath -> IO [String]
scanPathsInFile fp = do
    ex <- doesFileExist fp
    if not ex
        then pure []
        else withBinaryFile fp ReadMode $ \h -> do
            raw <- hGetContents' h
            let isDelim c = not (isPrint c) || isSpace c || c `elem` ("\",'()[]{};=:@" :: String)
                splitToks "" = []
                splitToks s =
                    let (_, r0) = span isDelim s
                     in case r0 of
                            "" -> []
                            _ -> let (t, r1) = break isDelim r0 in t : splitToks r1
            pure [dropWhile (/= '/') t | t <- splitToks raw, '/' `elem` t]

findConfDirs :: Int -> FilePath -> IO [FilePath]
findConfDirs depth dir
    | depth < 0 = pure []
    | otherwise = do
        ex <- doesDirectoryExist dir
        if not ex
            then pure []
            else do
                entries <- listDirectory dir
                if "package.cache" `elem` entries
                    then pure [dir]
                    else
                        fmap concat $
                            mapM
                                ( \e -> do
                                    let full = dir </> e
                                    isD <- doesDirectoryExist full
                                    if isD then findConfDirs (depth - 1) full else pure []
                                )
                                entries

findStorePkgDbs :: FilePath -> IO [FilePath]
findStorePkgDbs planJson = do
    paths <- scanPathsInFile planJson
    cands <- fmap concat (mapM (ancestorPkgDb 6) paths)
    pure (nub cands)
  where
    ancestorPkgDb :: Int -> FilePath -> IO [FilePath]
    ancestorPkgDb n p
        | n <= 0 = pure []
        | otherwise = do
            let db = p </> "package.db"
            ok <- doesDirectoryExist db
            let parent = takeDirectory p
            rest <- if parent == p then pure [] else ancestorPkgDb (n - 1) parent
            pure (if ok then db : rest else rest)

findPluginUnitArgs :: [FilePath] -> IO [String]
findPluginUnitArgs dbs = do
    confs <- fmap concat (mapM listPluginConfs dbs)
    case confs of
        [] ->
            pure
                [ "-package"
                , "dependent-gpu-plugin"
                , "-package"
                , "dependent-gpu"
                , "-package"
                , "dependent-base"
                ]
        fp : _ -> do
            txt <- readFile fp
            let ls = lines txt
                mId = case [dropWhile isSpace (drop 3 l) | l <- ls, "id:" `isPrefixOf` l] of
                    uid : _ | not (null uid) -> Just uid
                    _ -> Nothing
                deps = parseFieldWords "depends:" ls
            case mId of
                Nothing ->
                    pure
                        [ "-package"
                        , "dependent-gpu-plugin"
                        , "-package"
                        , "dependent-gpu"
                        , "-package"
                        , "dependent-base"
                        ]
                Just uid ->
                    pure $
                        ["-hide-all-packages", "-package-id", uid, "-plugin-package-id", uid]
                            ++ concatMap (\d -> ["-package-id", d]) deps
  where
    listPluginConfs dbDir = do
        ex <- doesDirectoryExist dbDir
        if not ex
            then pure []
            else do
                entries <- listDirectory dbDir
                pure
                    [ dbDir </> e
                    | e <- entries
                    , "dependent-gpu-plugin-" `isPrefixOf` e
                    , ".conf" `isSuffixOf` e
                    ]
    parseFieldWords key = go
      where
        go [] = []
        go (l : rest)
            | key `isPrefixOf` l =
                let firstLine = drop (length key) l
                    contLines =
                        takeWhile
                            ( \x -> case x of
                                c : _ -> isSpace c
                                [] -> False
                            )
                            rest
                 in words (unlines (firstLine : contLines))
            | otherwise = go rest

discoverPkgArgs :: IO [String]
discoverPkgArgs = do
    exePath <- getExecutablePath
    mbBuildRoot <- findBuildRoot (takeDirectory exePath)
    case mbBuildRoot of
        Nothing ->
            pure
                [ "-package"
                , "dependent-gpu-plugin"
                , "-package"
                , "dependent-gpu"
                , "-package"
                , "dependent-base"
                ]
        Just root -> do
            localDbs <- findConfDirs 8 root
            storeDbs <- findStorePkgDbs (root </> "cache" </> "plan.json")
            let matchingFlavour d
                    | "/opt/" `isInfixOf` exePath = not ("/noopt/" `isInfixOf` d)
                    | "/noopt/" `isInfixOf` exePath = not ("/opt/" `isInfixOf` d)
                    | otherwise = True
                filteredLocal = filter matchingFlavour localDbs
                chosen = nub (storeDbs ++ filteredLocal)
            unitArgs <- findPluginUnitArgs filteredLocal
            pure (("-package-env=-" : ["-package-db=" ++ db | db <- chosen]) ++ unitArgs)

checkNegativeFixture :: FilePath -> [(String, String)] -> [String] -> FilePath -> String -> FilePath -> String -> IO ()
checkNegativeFixture ghcPath cleanEnv pkgArgs outDir label fixturePath expectSubstr = do
    let args =
            pkgArgs
                ++ [ "-c"
                   , "-O0"
                   , "-outputdir"
                   , outDir
                   , fixturePath
                   ]
    (ec, out, err) <- readCreateProcessWithExitCode ((proc ghcPath args){env = Just cleanEnv}) ""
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

    -- Compile-time negative rejection tests when GHC_UNDER_TEST is provided.
    mGhc <- lookupEnv "GHC_UNDER_TEST"
    case mGhc of
        Nothing -> putStrLn "  (GHC_UNDER_TEST unset; skipping subprocess compile-time negative fixture checks)"
        Just ghcPath -> do
            putStrLn "=== Compile-Time Negative Rejection Tests ==="
            mPkgEnv <- lookupEnv "GHC_PLUGIN_TEST_ARGS"
            pkgArgs <- case mPkgEnv of
                Just raw ->
                    pure $
                        words raw
                            ++ [ "-package"
                               , "dependent-gpu-plugin"
                               , "-package"
                               , "dependent-gpu"
                               , "-package"
                               , "dependent-base"
                               ]
                Nothing -> discoverPkgArgs
            curEnv <- getEnvironment
            let cleanEnv = filter (\(k, _) -> k /= "GHC_ENVIRONMENT" && k /= "GHC_PACKAGE_PATH") curEnv
            let fixDir = "test" </> "fixtures"
            exists <- doesFileExist (fixDir </> "NegPartial.hs")
            let baseDir = if exists then fixDir else "dependent-gpu-plugin" </> "test" </> "fixtures"
            tmpBase <- getTemporaryDirectory
            let outDir = tmpBase </> "dependent-gpu-plugin-neg-out"
            createDirectoryIfMissing True outDir
            checkNegativeFixture ghcPath cleanEnv pkgArgs outDir "NegPartial (error)" (baseDir </> "NegPartial.hs") "partial or impure operation rejected at compile time"
            checkNegativeFixture ghcPath cleanEnv pkgArgs outDir "NegIncomplete (non-exhaustive case)" (baseDir </> "NegIncomplete.hs") "rejected at compile time"
            checkNegativeFixture ghcPath cleanEnv pkgArgs outDir "NegPurePrimop (Word32 under :pure)" (baseDir </> "NegPurePrimop.hs") "pure mode"
            removePathForcibly outDir

    putStrLn "ALL dependent-gpu-plugin tests PASSED."
