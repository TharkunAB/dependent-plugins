{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}

{-@ LIQUID "--ple" @-}

module Main (main) where

import Control.Exception (bracket)
import Control.Monad (unless)
import Data.Char (isPrint, isSpace)
import Data.List (isInfixOf, isPrefixOf, isSuffixOf, nub)
import Data.Type.Equality ((:~:) (Refl))
import GHC.TypeNats qualified as TN
import System.Directory (
    createDirectoryIfMissing,
    doesDirectoryExist,
    doesFileExist,
    getTemporaryDirectory,
    listDirectory,
    removeDirectoryRecursive,
 )
import System.Environment (getEnvironment, getExecutablePath, lookupEnv)
import System.Exit (ExitCode (..), exitFailure)
import System.FilePath (takeDirectory, (</>))
import System.IO (IOMode (ReadMode), hGetContents', withBinaryFile)
import System.Process (CreateProcess (env), proc, readCreateProcessWithExitCode)

import Dependent.Liquid (
    LiquidConfig (..),
    Proof,
    Refined (..),
    byLiquid,
    castLiquid,
    checkByLiquid,
    checkLiquid,
    defaultLiquidConfig,
    liquid,
    liquidAssume,
    liquidRefl,
    refine,
    refineBy,
    setPleFuel,
    setTimeoutMs,
    unrefine,
    usingLiquid,
    withRefined,
    (&:),
 )
import Dependent.Liquid.ProofCombinators (trivial, (?))
import Dependent.Plugin.Liquid (
    LiquidPluginOpts (..),
    SolverPolicy (..),
    parseLiquidPluginOpts,
 )
import ImportedSpecs (
    Nat (..),
    Vec (..),
    absInt (..),
    accPlus (..),
    accPlusEq,
    addInt (..),
    doubleInt (..),
    geZeroInt (..),
    halfEvenLemma,
    halfNat (..),
    isEvenInt (..),
    isEvenNat (..),
    mul (..),
    mulDistrib,
    mulInt (..),
    opaqueIdLaw,
    opaqueNatFn,
    plus (..),
    plusAssoc,
    plusComm,
    plusSuccRight,
    revAcc (..),
    revAccEq,
    reverseNat (..),
    vecToList,
 )

-- ---------------------------------------------------------------------------
-- 1. Direct Arithmetic & PLE Proofs via 'liquid' / 'liquidRefl' / 'checkLiquid'
-- ---------------------------------------------------------------------------

intPlusComm :: foreach (x :: Int) (y :: Int) -> addInt x y :~: addInt y x
intPlusComm _ _ = liquidRefl

intMulDistrib :: foreach (x :: Int) (y :: Int) (z :: Int) -> mulInt x (addInt y z) :~: addInt (mulInt x y) (mulInt x z)
intMulDistrib _ _ _ = liquid

intAbsNonNeg :: foreach (x :: Int) -> geZeroInt (absInt x) :~: True
intAbsNonNeg _ = liquid

evenDoubleInt :: foreach (k :: Int) -> isEvenInt (doubleInt k) :~: True
evenDoubleInt _ = liquid

typeNatAssoc ::
    forall (a :: TN.Nat) (b :: TN.Nat) (c :: TN.Nat).
    ((a TN.+ b) TN.+ c) :~: (a TN.+ (b TN.+ c))
typeNatAssoc = liquidRefl

typeNatAddSubCancel ::
    forall (a :: TN.Nat) (b :: TN.Nat).
    ((a TN.+ b) TN.- b) :~: a
typeNatAddSubCancel = checkLiquid (setPleFuel 6 (setTimeoutMs 1500 defaultLiquidConfig))

-- ---------------------------------------------------------------------------
-- 2. Importing Cross-Module & Same-Module {-@ ... @-} Proofs + Vec Transport
-- ---------------------------------------------------------------------------

{-@ localDouble :: n:ImportedSpecs.Nat -> ImportedSpecs.Nat @-}
{-@ reflect localDouble @-}
localDouble :: Nat -> Nat
localDouble Zero = Zero
localDouble (Succ n) = Succ (Succ (localDouble n))

{-@ localDoubleEqPlus :: n:ImportedSpecs.Nat -> { localDouble n == plus n n } @-}
localDoubleEqPlus :: Nat -> Proof
localDoubleEqPlus Zero = trivial
localDoubleEqPlus (Succ n) =
    localDoubleEqPlus n ? plusSuccRight n n

sameModuleDoubleLaw :: foreach (n :: Nat) -> localDouble n :~: plus n n
sameModuleDoubleLaw n = byLiquid (localDoubleEqPlus n)

vecComm :: foreach (m :: Nat) (n :: Nat) -> Vec Int (plus m n) -> Vec Int (plus n m)
vecComm m n xs = castLiquid (byLiquid (plusComm m n)) xs

vecAssoc ::
    foreach (a :: Nat) (b :: Nat) (c :: Nat) ->
    Vec Int (plus (plus a b) c) ->
    Vec Int (plus a (plus b c))
vecAssoc a b c xs =
    castLiquid (checkByLiquid (setPleFuel 8 defaultLiquidConfig) (plusAssoc a b c)) xs

vecMulDistrib ::
    foreach (a :: Nat) (b :: Nat) (c :: Nat) ->
    Vec Int (mul a (plus b c)) ->
    Vec Int (plus (mul a b) (mul a c))
vecMulDistrib a b c xs = castLiquid (byLiquid (mulDistrib a b c)) xs

toAccVec :: foreach (m :: Nat) (n :: Nat) -> Vec Int (plus m n) -> Vec Int (accPlus m n)
toAccVec m n xs = castLiquid (byLiquid (accPlusEq m n)) xs

fromAccVec :: foreach (m :: Nat) (n :: Nat) -> Vec Int (accPlus m n) -> Vec Int (plus m n)
fromAccVec m n xs = castLiquid (byLiquid (accPlusEq m n)) xs

-- | Chaining two Liquid 'Proof' lemmas with '(?)' inside a single 'byLiquid'.
accToSwappedPlus :: foreach (m :: Nat) (n :: Nat) -> Vec Int (accPlus m n) -> Vec Int (plus n m)
accToSwappedPlus m n xs =
    castLiquid (byLiquid (accPlusEq m n ? plusComm m n)) xs

fromAccViaUsing :: foreach (m :: Nat) (n :: Nat) -> Vec Int (accPlus m n) -> Vec Int (plus m n)
fromAccViaUsing m n xs =
    usingLiquid (byLiquid @(accPlus m n) @(plus m n) (accPlusEq m n)) xs

revAccLaw :: foreach (xs :: [Nat]) -> revAcc xs '[] :~: reverseNat xs
revAccLaw xs = byLiquid (revAccEq xs)

evenHalfRoundtrip ::
    foreach (n :: Nat) ->
    (isEvenNat n ~ True) =>
    plus (halfNat n) (halfNat n) :~: n
evenHalfRoundtrip n = byLiquid (halfEvenLemma n)

explicitAssumedLaw :: foreach (n :: Nat) -> opaqueNatFn n :~: n
explicitAssumedLaw n = liquidAssume (opaqueIdLaw n)

-- ---------------------------------------------------------------------------
-- 3. Pure Dependent Haskell Inductive Proofs with Strict '(&:)' / 'usingLiquid'
-- ---------------------------------------------------------------------------

depPlusRightZero :: foreach (m :: Nat) -> plus m Zero :~: m
depPlusRightZero Zero = liquid
depPlusRightZero (Succ m) = usingLiquid (depPlusRightZero m) liquid

depPlusSuccRight :: foreach (m :: Nat) (n :: Nat) -> plus m (Succ n) :~: Succ (plus m n)
depPlusSuccRight Zero _ = liquid
depPlusSuccRight (Succ m) n = depPlusSuccRight m n &: liquid

depPlusComm :: foreach (m :: Nat) (n :: Nat) -> plus m n :~: plus n m
depPlusComm Zero n = depPlusRightZero n &: liquid
depPlusComm (Succ m) n = depPlusComm m n &: depPlusSuccRight n m &: liquid

-- ---------------------------------------------------------------------------
-- 4. First-Class Refinement Subset Types ('Refined', 'refine', 'withRefined')
-- ---------------------------------------------------------------------------

isPosNat :: Nat -> Bool
isPosNat Zero = False
isPosNat (Succ _) = True

type PosNat = Refined Nat isPosNat

mkPosTwo :: PosNat
mkPosTwo = refine (Succ (Succ Zero))

addPosNat :: PosNat -> PosNat -> PosNat
addPosNat x y =
    withRefined x (\a -> withRefined y (\b -> refine (plus a b)))

{-@ doubleIsEvenLemma :: n:ImportedSpecs.Nat -> { isEvenNat (localDouble n) } @-}
doubleIsEvenLemma :: Nat -> Proof
doubleIsEvenLemma Zero = trivial
doubleIsEvenLemma (Succ n) = doubleIsEvenLemma n

mkEvenNatFromLiquid :: foreach (n :: Nat) -> Refined Nat isEvenNat
mkEvenNatFromLiquid n =
    refineBy (doubleIsEvenLemma n) (localDouble n)

isPosInt :: Int -> Bool
isPosInt v = v > 0

gtFiveInt :: Int -> Bool
gtFiveInt v = v > 5

weakenGreaterFiveToPos ::
    foreach (x :: Int) ->
    (gtFiveInt x ~ True) =>
    Refined Int (\v -> isPosInt v)
weakenGreaterFiveToPos x = refine x

-- ---------------------------------------------------------------------------
-- Subprocess Compiler & Package-DB Discovery
-- ---------------------------------------------------------------------------

data TestCompiler = TestCompiler
    { tcGhc :: !FilePath
    , tcPkgDbFlags :: ![String]
    }
    deriving (Show)

discoverTestCompiler :: IO TestCompiler
discoverTestCompiler = do
    exePath <- getExecutablePath
    mbBuildRoot <- findBuildRoot (takeDirectory exePath)
    mbEnvGhc <- lookupEnv "GHC_UNDER_TEST"
    ghcBin <-
        case mbEnvGhc of
            Just g | not (null g) -> pure g
            _ -> do
                mbMaps <- findGhcFromProcMaps
                case (mbMaps, mbBuildRoot) of
                    (Just g, _) -> pure g
                    (Nothing, Just root) -> maybe "ghc" id <$> findGhcInCache root
                    (Nothing, Nothing) -> pure "ghc"
    pkgFlags <-
        case mbBuildRoot of
            Just root -> findPackageDbs exePath root
            Nothing ->
                pure
                    [ "-package"
                    , "dependent-liquid-haskell-plugin"
                    , "-plugin-package"
                    , "dependent-liquid-haskell-plugin"
                    ]
    pure TestCompiler{tcGhc = ghcBin, tcPkgDbFlags = pkgFlags}

findGhcFromProcMaps :: IO (Maybe FilePath)
findGhcFromProcMaps = do
    hasMaps <- doesFileExist "/proc/self/maps"
    if not hasMaps
        then pure Nothing
        else do
            txt <- readFile "/proc/self/maps"
            let soPaths = [tok | ln <- lines txt, tok <- words ln, "/libHS" `isInfixOf` tok]
            cands <- fmap concat (mapM (ancestorBins 6 . takeDirectory) (nub soPaths))
            pure $ case cands of
                g : _ -> Just g
                [] -> Nothing
  where
    ancestorBins :: Int -> FilePath -> IO [FilePath]
    ancestorBins n dir
        | n <= 0 = pure []
        | otherwise = do
            let cand = dir </> "bin" </> "ghc"
            ok <- doesFileExist cand
            let parent = takeDirectory dir
            rest <- if parent == dir then pure [] else ancestorBins (n - 1) parent
            pure (if ok then cand : rest else rest)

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

findGhcInCache :: FilePath -> IO (Maybe FilePath)
findGhcInCache root = do
    let files = [root </> "cache" </> "compiler", root </> "cache" </> "plan.json"]
    paths <- fmap concat (mapM scanPathsInFile files)
    let ghcPaths = [t | t <- paths, "/bin/ghc" `isSuffixOf` t]
    existing <- filterM' doesFileExist ghcPaths
    pure $ case existing of
        p : _ -> Just p
        [] -> Nothing
  where
    filterM' _ [] = pure []
    filterM' p (x : xs) = do
        b <- p x
        rest <- filterM' p xs
        pure (if b then x : rest else rest)

findPackageDbs :: FilePath -> FilePath -> IO [String]
findPackageDbs exePath root = do
    localDbs <- findConfDirs 8 root
    storeDbs <- findStorePkgDbs (root </> "cache" </> "plan.json")
    let matchingFlavour d
            | "/opt/" `isInfixOf` exePath = not ("/noopt/" `isInfixOf` d)
            | "/noopt/" `isInfixOf` exePath = not ("/opt/" `isInfixOf` d)
            | otherwise = True
        chosen = nub (storeDbs ++ filter matchingFlavour localDbs)
    unitIds <- fmap concat (mapM findPluginUnitIds chosen)
    let pkgSel =
            case unitIds of
                uid : _ -> ["-package-id", uid, "-plugin-package-id", uid]
                [] ->
                    [ "-package"
                    , "dependent-liquid-haskell-plugin"
                    , "-plugin-package"
                    , "dependent-liquid-haskell-plugin"
                    ]
    pure (["-package-db=" ++ db | db <- chosen] ++ pkgSel)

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

findPluginUnitIds :: FilePath -> IO [String]
findPluginUnitIds dbDir = do
    entries <- listDirectory dbDir
    let confs =
            [ dbDir </> e
            | e <- entries
            , "dependent-liquid-haskell-plugin" `isPrefixOf` e
            , ".conf" `isSuffixOf` e
            ]
    fmap concat $
        mapM
            ( \fp -> do
                txt <- readFile fp
                pure [dropWhile isSpace (drop 3 l) | l <- lines txt, "id:" `isPrefixOf` l]
            )
            confs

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

runGhcSource :: TestCompiler -> FilePath -> String -> [String] -> String -> IO (ExitCode, String)
runGhcSource tc workDir modFile extraFlags src = do
    let srcPath = workDir </> modFile
        outDir = workDir </> ("out-" ++ map (\c -> if c `elem` ("/.:-=" :: String) then '_' else c) modFile)
    createDirectoryIfMissing True outDir
    writeFile srcPath src
    curEnv <- getEnvironment
    let cleanEnv = filter (\(k, _) -> k /= "GHC_ENVIRONMENT" && k /= "GHC_PACKAGE_PATH") curEnv
        args =
            ["-package-env=-"]
                ++ tcPkgDbFlags tc
                ++ [ "-fforce-recomp"
                   , "-fno-diagnostics-show-caret"
                   , "-dcore-lint"
                   , "-dstg-lint"
                   , "-outputdir"
                   , outDir
                   ]
                ++ extraFlags
                ++ [srcPath]
    (code, out, err) <- readCreateProcessWithExitCode ((proc (tcGhc tc) args){env = Just cleanEnv}) ""
    pure (code, unwords (words (out ++ "\n" ++ err)))

assert :: String -> Bool -> IO ()
assert label ok
    | ok = pure ()
    | otherwise = do
        putStrLn ("FAIL: " ++ label)
        exitFailure

assertCompileFailsWith :: TestCompiler -> FilePath -> String -> String -> [String] -> String -> IO ()
assertCompileFailsWith tc workDir label modFile substrings src = do
    (code, diag) <- runGhcSource tc workDir modFile ["-O2"] src
    case code of
        ExitSuccess -> do
            putStrLn ("FAIL [" ++ label ++ "]: expected compile error, but GHC succeeded!")
            exitFailure
        ExitFailure _ ->
            mapM_
                ( \needle ->
                    unless (needle `isInfixOf` diag) $ do
                        putStrLn ("FAIL [" ++ label ++ "]: missing '" ++ needle ++ "' in diagnostic:\n" ++ diag)
                        exitFailure
                )
                substrings

assertCompileSucceeds :: TestCompiler -> FilePath -> String -> String -> [String] -> String -> IO ()
assertCompileSucceeds tc workDir label modFile extraFlags src = do
    (code, diag) <- runGhcSource tc workDir modFile extraFlags src
    case code of
        ExitSuccess -> pure ()
        ExitFailure c -> do
            putStrLn ("FAIL [" ++ label ++ "]: expected compile success, exited " ++ show c ++ ":\n" ++ diag)
            exitFailure

-- ---------------------------------------------------------------------------
-- Main Test Runner
-- ---------------------------------------------------------------------------

main :: IO ()
main = do
    -- 1. Option parser smoke tests
    assert
        "parseLiquidPluginOpts defaults"
        (parseLiquidPluginOpts [] == Right (LiquidPluginOpts defaultLiquidConfig PolicyExplicit False []))
    assert
        "parseLiquidPluginOpts flags"
        ( parseLiquidPluginOpts ["policy=auto,ple-fuel=12,timeout-ms=3000,allow-assume,--counter-examples"]
            == Right (LiquidPluginOpts (LiquidConfig 12 3000) PolicyAuto True ["--counter-examples"])
        )

    -- 2. Runtime execution of transported indexed vectors & witnesses
    let two = Succ (Succ Zero)
        one = Succ Zero
        v3 = VCons 10 (VCons 20 (VCons 30 VNil))
        v2 = VCons 100 (VCons 200 VNil)
        accV3 = toAccVec (Succ (Succ Zero)) (Succ Zero) v3
    assert "vecComm preserves elements" (vecToList (vecComm (Succ (Succ Zero)) (Succ Zero) v3) == [10, 20, 30])
    assert "vecAssoc preserves elements" (vecToList (vecAssoc (Succ Zero) (Succ Zero) (Succ Zero) v3) == [10, 20, 30])
    assert "vecMulDistrib preserves elements" (vecToList (vecMulDistrib (Succ Zero) (Succ Zero) (Succ Zero) v2) == [100, 200])
    assert "fromAccVec preserves elements" (vecToList (fromAccVec (Succ (Succ Zero)) (Succ Zero) accV3) == [10, 20, 30])
    assert "accToSwappedPlus preserves elements" (vecToList (accToSwappedPlus (Succ (Succ Zero)) (Succ Zero) accV3) == [10, 20, 30])
    assert "fromAccViaUsing preserves elements" (vecToList (fromAccViaUsing (Succ (Succ Zero)) (Succ Zero) accV3) == [10, 20, 30])

    let i7 = 7 :: Int
        im3 = -3 :: Int
        i4 = 4 :: Int
        i5 = 5 :: Int
        im2 = -2 :: Int
        im42 = -42 :: Int
        im9 = -9 :: Int
    () <- case intPlusComm i7 im3 of Refl -> pure ()
    () <- case intMulDistrib i4 i5 im2 of Refl -> pure ()
    () <- case intAbsNonNeg im42 of Refl -> pure ()
    () <- case evenDoubleInt im9 of Refl -> pure ()
    () <- case typeNatAssoc @3 @5 @8 of Refl -> pure ()
    () <- case typeNatAddSubCancel @9 @4 of Refl -> pure ()
    () <- case sameModuleDoubleLaw two of Refl -> pure ()
    () <- case revAccLaw [Zero, one, two] of Refl -> pure ()
    () <- case evenHalfRoundtrip (Succ (Succ Zero)) of Refl -> pure ()
    () <- case explicitAssumedLaw two of Refl -> pure ()
    () <- case depPlusComm two one of Refl -> pure ()

    let p4 = addPosNat mkPosTwo mkPosTwo
        _ = weakenGreaterFiveToPos
    assert "Refined PosNat addition" (unrefine p4 == Succ (Succ (Succ (Succ Zero))))
    assert "Refined Nat via Liquid lemma" (unrefine (mkEvenNatFromLiquid one) == two)

    -- 3. Compile-fail negative tests & -O1/-O2 Core/STG Lint subprocess checks
    tc <- discoverTestCompiler
    tmpBase <- getTemporaryDirectory
    let workDir = tmpBase </> "dependent-liquid-haskell-neg-tests"
    bracket (createDirectoryIfMissing True workDir >> pure workDir) removeDirectoryRecursive $ \dir -> do
        -- Negative 1: False equation on Nat via liquidRefl rejected by LiquidHaskellBoot
        assertCompileFailsWith
            tc
            dir
            "false-nat-liquidRefl"
            "NegFalseNat.hs"
            ["Liquid Type Mismatch"]
            ( unlines
                [ "{-# LANGUAGE DataKinds, DependentTypes #-}"
                , "{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}"
                , "module NegFalseNat where"
                , "import Data.Type.Equality ((:~:))"
                , "import Dependent.Liquid (liquidRefl)"
                , "data Nat = Zero | Succ Nat"
                , "plus :: Nat -> Nat -> Nat"
                , "plus Zero n = n"
                , "plus (Succ m) n = Succ (plus m n)"
                , "bad :: foreach (m :: Nat) -> plus m Zero :~: Succ m"
                , "bad _ = liquidRefl"
                ]
            )

        -- Negative 2: Off-by-one Vec index transport rejected by LiquidHaskellBoot
        assertCompileFailsWith
            tc
            dir
            "off-by-one-vec"
            "NegVecIndex.hs"
            ["Liquid Type Mismatch"]
            ( unlines
                [ "{-# LANGUAGE DataKinds, DependentTypes, GADTs #-}"
                , "{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}"
                , "module NegVecIndex where"
                , "import Dependent.Liquid (castLiquid, liquidRefl)"
                , "data Nat = Zero | Succ Nat"
                , "data Vec a (n :: Nat) where"
                , "  VNil :: Vec a Zero"
                , "  VCons :: a -> Vec a n -> Vec a (Succ n)"
                , "plus :: Nat -> Nat -> Nat"
                , "plus Zero n = n"
                , "plus (Succ m) n = Succ (plus m n)"
                , "badVec :: foreach (m :: Nat) -> Vec Int (plus m (Succ Zero)) -> Vec Int m"
                , "badVec _ xs = castLiquid liquidRefl xs"
                ]
            )

        -- Negative 3: Stuck GHC.TypeNats underflow (0 - 1 ~ 0 must NOT be proved!)
        assertCompileFailsWith
            tc
            dir
            "typenats-underflow"
            "NegTypeNatSub.hs"
            ["Liquid Type Mismatch"]
            ( unlines
                [ "{-# LANGUAGE DataKinds, DependentTypes, TypeOperators #-}"
                , "{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}"
                , "module NegTypeNatSub where"
                , "import Data.Type.Equality ((:~:))"
                , "import GHC.TypeNats qualified as TN"
                , "import Dependent.Liquid (liquid)"
                , "badSub :: (0 TN.- 1) :~: 0"
                , "badSub = liquid"
                ]
            )

        -- Negative 4: Unverified false {-@ ... @-} claim rejected even without byLiquid
        assertCompileFailsWith
            tc
            dir
            "false-liquid-spec-comment"
            "NegFalseSpec.hs"
            ["Liquid Type Mismatch"]
            ( unlines
                [ "{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}"
                , "{-@ LIQUID \"--ple\" @-}"
                , "module NegFalseSpec where"
                , "import Dependent.Liquid.ProofCombinators (Proof, trivial)"
                , "data Peano = Zero | Succ Peano"
                , "{-@ reflect plus @-}"
                , "plus :: Peano -> Peano -> Peano"
                , "plus Zero n = n"
                , "plus (Succ m) n = Succ (plus m n)"
                , "{-@ badClaim :: m:Peano -> { plus m Zero == Succ m } @-}"
                , "badClaim :: Peano -> Proof"
                , "badClaim _ = trivial"
                ]
            )

        -- Negative 5: Non-terminating circular {-@ ... @-} proof rejected by LH termination checker
        assertCompileFailsWith
            tc
            dir
            "circular-liquid-proof"
            "NegCircularSpec.hs"
            ["Termination Error"]
            ( unlines
                [ "{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}"
                , "module NegCircularSpec where"
                , "import Dependent.Liquid.ProofCombinators (Proof)"
                , "data Peano = Zero | Succ Peano"
                , "{-@ badLoop :: m:Peano -> { m == Succ m } @-}"
                , "badLoop :: Peano -> Proof"
                , "badLoop m = badLoop m"
                ]
            )

        -- Negative 6: Reachable 'impossible' branch rejected by LiquidHaskellBoot
        assertCompileFailsWith
            tc
            dir
            "reachable-impossible"
            "NegImpossible.hs"
            ["Liquid Type Mismatch"]
            ( unlines
                [ "{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}"
                , "module NegImpossible where"
                , "import Dependent.Liquid.ProofCombinators (Proof, impossible, trivial)"
                , "data Peano = Zero | Succ Peano"
                , "{-@ badImp :: n:Peano -> { n == Zero } @-}"
                , "badImp :: Peano -> Proof"
                , "badImp Zero = trivial"
                , "badImp (Succ _) = impossible \"not actually unreachable\""
                ]
            )

        -- Negative 7: Missing precondition at byLiquid site rejected by LiquidHaskellBoot
        assertCompileFailsWith
            tc
            dir
            "unsatisfied-lemma-precondition"
            "NegPrecond.hs"
            ["Liquid Type Mismatch"]
            ( unlines
                [ "{-# LANGUAGE DataKinds, DependentTypes #-}"
                , "{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}"
                , "module NegPrecond where"
                , "import Data.Type.Equality ((:~:))"
                , "import Dependent.Liquid (byLiquid)"
                , "import Dependent.Liquid.ProofCombinators (Proof, impossible, trivial)"
                , "data Peano = Zero | Succ Peano"
                , "{-@ measure isZero @-}"
                , "isZero :: Peano -> Bool"
                , "isZero Zero = True"
                , "isZero (Succ _) = False"
                , "{-@ onlyZero :: n:{v:Peano | isZero v} -> { n == Zero } @-}"
                , "onlyZero :: Peano -> Proof"
                , "onlyZero Zero = trivial"
                , "onlyZero (Succ _) = impossible \"non-zero\""
                , "badCaller :: foreach (n :: Peano) -> n :~: Zero"
                , "badCaller n = byLiquid (onlyZero n)"
                ]
            )

        -- Negative 8: Silent import of 'assume' spec via byLiquid rejected
        assertCompileFailsWith
            tc
            dir
            "reject-silent-assume"
            "NegSilentAssume.hs"
            ["marked 'assume'", "liquidAssume"]
            ( unlines
                [ "{-# LANGUAGE DataKinds, DependentTypes #-}"
                , "{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}"
                , "module NegSilentAssume where"
                , "import Data.Type.Equality ((:~:))"
                , "import Dependent.Liquid (byLiquid)"
                , "import Dependent.Liquid.ProofCombinators (Proof, trivial)"
                , "data Peano = Zero | Succ Peano"
                , "{-@ measure extFn :: Peano -> Peano @-}"
                , "extFn :: Peano -> Peano"
                , "extFn x = x"
                , "{-# NOINLINE extFn #-}"
                , "{-@ assume extAx :: n:Peano -> { extFn n == n } @-}"
                , "extAx :: Peano -> Proof"
                , "extAx _ = trivial"
                , "badImport :: foreach (n :: Peano) -> extFn n :~: n"
                , "badImport n = byLiquid (extAx n)"
                ]
            )

        -- Negative 9: Invalid 'refine' subset construction rejected by LiquidHaskellBoot
        assertCompileFailsWith
            tc
            dir
            "invalid-refine"
            "NegRefine.hs"
            ["Liquid Type Mismatch"]
            ( unlines
                [ "{-# LANGUAGE DataKinds, DependentTypes #-}"
                , "{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid #-}"
                , "module NegRefine where"
                , "import Dependent.Liquid (Refined, refine)"
                , "data Nat = Zero | Succ Nat"
                , "isPosNat :: Nat -> Bool"
                , "isPosNat Zero = False"
                , "isPosNat (Succ _) = True"
                , "badPos :: Refined Nat isPosNat"
                , "badPos = refine Zero"
                ]
            )

        -- Positive 10: policy=auto discharges bare nominal equalities cleanly at -O1 and -O2 -dcore-lint -dstg-lint
        let autoSrc =
                unlines
                    [ "{-# LANGUAGE DataKinds, DependentTypes, GADTs, ListTuplePuns #-}"
                    , "{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Liquid -fplugin-opt=Dependent.Plugin.Liquid:policy=auto #-}"
                    , "module PosAutoPolicy where"
                    , "addInt :: Int -> Int -> Int"
                    , "addInt x y = x + y"
                    , "data Vec a (n :: Int) where"
                    , "  MkVec :: [a] -> Vec a n"
                    , "swapVec :: foreach (x :: Int) (y :: Int) -> Vec Int (addInt x y) -> Vec Int (addInt y x)"
                    , "swapVec _ _ v = v"
                    ]
        assertCompileSucceeds tc dir "policy-auto-O1" "PosAutoPolicy.hs" ["-O1"] autoSrc
        assertCompileSucceeds tc dir "policy-auto-O2" "PosAutoPolicy.hs" ["-O2"] autoSrc

    putStrLn "All dependent-liquid-haskell-plugin positive, negative, and Core/STG Lint tests passed."
