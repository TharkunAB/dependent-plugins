{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}

{- |
Module      : Dependent.Plugin.Refined.Smt
Description : liquid-fixpoint SMT and Horn-clause solver bridge
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Thin adapter around @liquid-fixpoint@'s SMT-LIB2 backend
("Language.Fixpoint.Smt.Interface") and NNF Horn solver
("Language.Fixpoint.Horn.Solve"). Replaces custom SMT-LIB2 rendering,
process management, and Horn serialization with @liquid-fixpoint@'s typed
AST, theories, elaboration, and solver pipeline.
-}
module Dependent.Plugin.Refined.Smt (
    -- * Plugin configuration shared across layers
    TotalityPolicy (..),
    IntMode (..),
    RefinedPluginOpts (..),
    MeasureSpec (..),
    MeasureClause (..),
    defaultRefinedPluginOpts,
    parseRefinedPluginOpts,
    ensureZ3OnPath,

    -- * Fixpoint sort and expression builders
    bv64Sort,
    uninterpSort,
    fixSym,
    eInt,
    eBv64,
    eBool,
    eBvBin,
    eBvNeg,
    coerceBv64,
    eFunApp,
    mkFuncSort,

    -- * Solver execution and results
    SmtResult (..),
    ChcResult (..),
    checkValidityFixpoint,
    solveHornFixpoint,
    defaultIntQualifiers,
) where

import Control.Exception (SomeException, bracket, catch, displayException)
import Control.Monad (when)
import Control.Monad.IO.Class (liftIO)
import Control.Monad.State (evalStateT)
import Data.ByteString.Builder qualified as BB
import Data.ByteString.Lazy.Char8 qualified as LBS
import Data.Char (isAlphaNum, isSpace)
import Data.HashMap.Strict qualified as HM
import Data.List (intercalate, isPrefixOf)
import Data.Text qualified as T
import Numeric (readHex)
import SMTLIB.Backends qualified as SMTB
import System.Directory (doesFileExist, findExecutable)
import System.Environment (lookupEnv, setEnv)
import System.FilePath (searchPathSeparator, takeDirectory, (</>))
import Text.Read (readMaybe)

import Language.Fixpoint.Horn.Solve qualified as HornSolve
import Language.Fixpoint.Horn.Types qualified as H
import Language.Fixpoint.Smt.Interface qualified as Smt
import Language.Fixpoint.Smt.Theories qualified as Thy
import Language.Fixpoint.SortCheck qualified as SortCheck
import Language.Fixpoint.Types qualified as F
import Language.Fixpoint.Types.Config qualified as FC

-- ---------------------------------------------------------------------------
-- Plugin options
-- ---------------------------------------------------------------------------

-- | Totality policy for PLE unfolding of user functions.
data TotalityPolicy
    = -- | Reject @VerdictNotTotal@; accept @VerdictTotal@ and @TotalityUnchecked@.
      PolicyMoral
    | -- | Require @VerdictTotal@ on all imported function symbols.
      PolicyStrictTotal
    deriving (Eq, Show)

-- | Encoding mode for fixed-width Haskell 'Int'.
data IntMode
    = -- | Honest 64-bit two's-complement bitvector @BitVec Size64@ (default).
      IntBitVec64
    | -- | Unbounded mathematical @Int@ (explicit opt-in only).
      IntUnbounded
    deriving (Eq, Show)

-- | An affine constructor measure for a named algebraic datatype.
data MeasureSpec = MeasureSpec !String ![MeasureClause]
    deriving (Eq, Show)

-- | Constructor name, constant, and coefficients on recursive field positions.
data MeasureClause = MeasureClause !String !Integer ![(Int, Integer)]
    deriving (Eq, Show)

-- | Parsed options for "Dependent.Plugin.Refined".
data RefinedPluginOpts = RefinedPluginOpts
    { optPolicy :: !TotalityPolicy
    , optAllowAssuming :: !Bool
    , optIntMode :: !IntMode
    , optPleDepth :: !Int
    , optTimeoutSec :: !Int
    , optTrace :: !Bool
    , optZ3Path :: !(Maybe FilePath)
    , optMeasures :: ![MeasureSpec]
    }
    deriving (Eq, Show)

{- | Default options: @moral@, honest 64-bit @BitVec@ for 'Int', PLE depth 3,
5-second timeout, trace off.
-}
defaultRefinedPluginOpts :: RefinedPluginOpts
defaultRefinedPluginOpts =
    RefinedPluginOpts
        { optPolicy = PolicyMoral
        , optAllowAssuming = False
        , optIntMode = IntBitVec64
        , optPleDepth = 3
        , optTimeoutSec = 5
        , optTrace = False
        , optZ3Path = Nothing
        , optMeasures = []
        }

-- | Parse @-fplugin-opt=Dependent.Plugin.Refined:...@ flags.
parseRefinedPluginOpts :: [String] -> Either String RefinedPluginOpts
parseRefinedPluginOpts rawOpts =
    let tokens = filter (not . null) (concatMap splitComma rawOpts)
     in foldl' step (Right defaultRefinedPluginOpts) tokens
  where
    splitComma s = case break (== ',') s of
        (h, []) -> [trim h]
        (h, _ : t) -> trim h : splitComma t
    trim = reverse . dropWhile isSpace . reverse . dropWhile isSpace
    step (Left err) _ = Left err
    step (Right o) tok = case tok of
        "moral" -> Right o{optPolicy = PolicyMoral}
        "strict-total" -> Right o{optPolicy = PolicyStrictTotal}
        "allow-assuming" -> Right o{optAllowAssuming = True}
        "bv64" -> Right o{optIntMode = IntBitVec64}
        "int-unbounded" -> Right o{optIntMode = IntUnbounded}
        "trace" -> Right o{optTrace = True}
        _
            | Just rest <- stripPrefix "ple-depth=" tok
            , Just n <- readMaybe rest
            , n >= 0 ->
                Right o{optPleDepth = n}
            | Just rest <- stripPrefix "timeout=" tok
            , Just n <- readMaybe rest
            , n > 0 ->
                Right o{optTimeoutSec = n}
            | Just rest <- stripPrefix "z3=" tok
            , not (null rest) ->
                Right o{optZ3Path = Just rest}
            | Just rest <- stripPrefix "measure=" tok ->
                case parseMeasure rest of
                    Just spec -> Right o{optMeasures = optMeasures o ++ [spec]}
                    Nothing -> Left ("Invalid Refined measure " ++ show rest ++ ". Use Type/Constructor:constant+coefficient@field, with fields numbered from zero.")
            | otherwise ->
                Left ("Unknown Dependent.Plugin.Refined option: " ++ tok)
    stripPrefix p s
        | p `isPrefixOf` s = Just (drop (length p) s)
        | otherwise = Nothing

-- | Parse constructor clauses with zero-based field projections.
parseMeasure :: String -> Maybe MeasureSpec
parseMeasure input = case pieces '/' input of
    name : first : rest | not (null name) ->
        MeasureSpec name <$> traverse clause (first : rest)
    _ -> Nothing
  where
    pieces sep xs = case break (== sep) xs of
        (part, []) -> [part]
        (part, _ : rest) -> part : pieces sep rest
    clause xs = case break (== ':') (reverse xs) of
        (rhs, ':' : con) | not (null con), constant : projections <- pieces '+' (reverse rhs) ->
            MeasureClause (reverse con) <$> readMaybe constant <*> traverse term projections
        _ -> Nothing
    term s = case break (== '@') s of
        (coeff, '@' : field) -> do
            i <- readMaybe field
            n <- readMaybe coeff
            if i >= 0 && i <= toInteger (maxBound :: Int)
                then Just (fromInteger i, n)
                else Nothing
        _ -> Nothing

{- | Ensure @z3@ is discoverable on @PATH@ for @liquid-fixpoint@ by checking
'optZ3Path', @Z3_PATH@, @PATH@, and @$HOME/.local/bin/z3@.
-}
ensureZ3OnPath :: RefinedPluginOpts -> IO ()
ensureZ3OnPath opts = do
    mbExplicit <- case optZ3Path opts of
        Just p -> pure (Just p)
        Nothing -> lookupEnv "Z3_PATH"
    case mbExplicit of
        Just p | not (null p) -> prependDirToPath (takeDirectory p)
        _ -> do
            mbOnPath <- findExecutable "z3"
            case mbOnPath of
                Just _ -> pure ()
                Nothing -> do
                    mbHome <- lookupEnv "HOME"
                    case mbHome of
                        Just h -> do
                            let candidate = h </> ".local" </> "bin" </> "z3"
                            exists <- doesFileExist candidate
                            when exists (prependDirToPath (takeDirectory candidate))
                        Nothing -> pure ()
  where
    prependDirToPath dir = do
        cur <- lookupEnv "PATH"
        let curStr = maybe "" id cur
            sep = [searchPathSeparator]
        when (not (dir `isPrefixOf` curStr)) $
            setEnv "PATH" (if null curStr then dir else dir ++ sep ++ curStr)

-- ---------------------------------------------------------------------------
-- Fixpoint sort and expression helpers
-- ---------------------------------------------------------------------------

-- | 64-bit bitvector sort in @liquid-fixpoint@ (@BitVec Size64@).
bv64Sort :: F.Sort
bv64Sort = F.sizedBitVecSort "Size64"

-- | Named uninterpreted sort in @liquid-fixpoint@.
uninterpSort :: String -> F.Sort
uninterpSort = F.fObj . F.dummyLoc . fixSym

-- | Sanitize an identifier into a @liquid-fixpoint@ / SMT-LIB2 safe 'F.Symbol'.
fixSym :: String -> F.Symbol
fixSym raw = F.symbol ("v_" ++ concatMap cleanChar raw)
  where
    cleanChar c
        | isAlphaNum c || c == '_' = [c]
        | c == '\'' = "_p"
        | c == ':' = "_c"
        | c == '.' = "_d"
        | c == '#' = "_h"
        | c == '$' = "_s"
        | otherwise = "_" ++ show (fromEnum c)

-- | Integer literal expression in @liquid-fixpoint@.
eInt :: Integer -> F.Expr
eInt n
    | n < 0 = F.ENeg (F.ECon (F.I (negate n)))
    | otherwise = F.ECon (F.I n)

-- | 64-bit bitvector literal expression via @liquid-fixpoint@'s @int_to_bv64@.
eBv64 :: Integer -> F.Expr
eBv64 n = F.EApp (F.EVar F.intbv64Name) (eInt n)

-- | Boolean literal expression in @liquid-fixpoint@.
eBool :: Bool -> F.Expr
eBool True = F.PTrue
eBool False = F.PFalse

-- | Binary 64-bit bitvector theory application (@bvadd@, @bvsgt@, etc.).
eBvBin :: F.Symbol -> F.Expr -> F.Expr -> F.Expr
eBvBin op a b = F.eApps (F.EVar op) [a, b]

-- | Unary 64-bit bitvector negation (@bvneg@).
eBvNeg :: F.Expr -> F.Expr
eBvNeg a = F.EApp (F.EVar "bvneg") a

{- | Coerce an integer literal expression into a 64-bit bitvector when the
target sort is 'bv64Sort'.
-}
coerceBv64 :: F.Sort -> F.Expr -> F.Expr
coerceBv64 s e
    | s == bv64Sort = case e of
        F.ECon (F.I n) -> eBv64 n
        F.ENeg (F.ECon (F.I n)) -> eBv64 (negate n)
        _ -> e
    | otherwise = e

-- | Apply a function symbol to zero or more arguments.
eFunApp :: F.Symbol -> [F.Expr] -> F.Expr
eFunApp f = F.eApps (F.EVar f)

-- | Construct a monomorphic Fixpoint function sort.
mkFuncSort :: [F.Sort] -> F.Sort -> F.Sort
mkFuncSort args res = F.mkFFunc 0 (args ++ [res])

-- ---------------------------------------------------------------------------
-- Solver execution via liquid-fixpoint
-- ---------------------------------------------------------------------------

-- | Outcome of a standard SMT validity query (proving @not goal@ is @unsat@).
data SmtResult
    = -- | Goal proved valid (negation is unsatisfiable).
      SmtValid
    | -- | Goal refuted with a counterexample model @(prettyBindings, rawModel)@.
      SmtCounterexample ![(F.Symbol, String)] !String
    | -- | Solver returned @unknown@ or timed out.
      SmtUnknown !String
    | -- | Solver execution or script error.
      SmtError !String
    deriving (Eq, Show)

-- | Outcome of a @liquid-fixpoint@ Horn safety query.
data ChcResult
    = -- | Safety query is safe; carries pretty-printed inferred KVar solution.
      ChcSafe !String
    | -- | Safety query is unsafe.
      ChcUnsafe !String
    | -- | Solver returned @unknown@ or timed out.
      ChcUnknown !String
    | -- | Solver execution or query error.
      ChcError !String
    deriving (Eq, Show)

makeFixpointConfig :: RefinedPluginOpts -> FC.Config
makeFixpointConfig opts =
    FC.defConfig
        { FC.solver = FC.Z3
        , FC.smtTimeout = Just (optTimeoutSec opts * 1000)
        , FC.save = False
        , FC.noStringTheory = True
        , FC.cores = Just 1
        }

{- | Check validity of @axioms /\ hyps ==> goal@ using @liquid-fixpoint@'s
"Language.Fixpoint.Smt.Interface" (elaboration + Z3 session + counterexample
extraction via @get-value@).
-}
checkValidityFixpoint ::
    RefinedPluginOpts ->
    -- | Query variables @(sym, sort)@ (queried for counterexample values on @sat@).
    [(F.Symbol, F.Sort)] ->
    -- | Uninterpreted function declarations @(sym, funcSort)@.
    [(F.Symbol, F.Sort)] ->
    -- | Background axioms (non-negativity invariants, quantified @SourceTable@ equations).
    [F.Expr] ->
    -- | Given hypotheses.
    [F.Expr] ->
    -- | Goal predicate to prove valid.
    F.Expr ->
    IO SmtResult
checkValidityFixpoint opts vars funs axioms hyps goal =
    ( do
        ensureZ3OnPath opts
        let cfg = makeFixpointConfig opts
            thyEnv = Thy.theorySymbols FC.Z3
            sEnv = F.fromListSEnv (vars ++ funs) <> F.mapSEnv F.tsSort thyEnv
            symEnv = F.symEnv cfg sEnv thyEnv [] F.emptySEnv []
            elab = SortCheck.elaborate (SortCheck.ElabParam (FC.solverFlags cfg) "dependent-refined" symEnv)
            needsMbqi = any hasForall axioms
            allAsserts = map elab (axioms ++ hyps ++ [F.PNot goal])
        bracket (Smt.makeContextWithSEnv cfg "" symEnv mempty) Smt.cleanupContext $ \ctx ->
            evalStateT
                ( do
                    when needsMbqi Smt.smtSetMbqi
                    mapM_ Smt.smtAssertDecl allAsserts
                    resp <- Smt.command Smt.CheckSat
                    case resp of
                        Smt.Unsat -> pure SmtValid
                        Smt.Sat -> do
                            (assigns, raw) <- liftIO (queryCounterexampleValues ctx (map fst vars))
                            pure (SmtCounterexample assigns raw)
                        Smt.Unknown -> pure (SmtUnknown "Z3 returned unknown")
                        Smt.Error t -> pure (SmtError (T.unpack t))
                        other -> pure (SmtError ("Unexpected SMT response: " ++ show other))
                )
                ctx
    )
        `catch` (\(e :: SomeException) -> pure (SmtError (displayException e)))
  where
    hasForall = \case
        F.PAll{} -> True
        F.PAnd ps -> any hasForall ps
        F.POr ps -> any hasForall ps
        F.PNot p -> hasForall p
        F.PImp a b -> hasForall a || hasForall b
        _ -> False

{- | Query Z3's @get-value@ directly on @liquid-fixpoint@'s live SMT backend
for all declared query variables.
-}
queryCounterexampleValues :: Smt.Context -> [F.Symbol] -> IO ([(F.Symbol, String)], String)
queryCounterexampleValues _ [] = pure ([], "")
queryCounterexampleValues ctx syms = do
    let symsStr = unwords (map (T.unpack . F.symbolSafeText) syms)
        cmd = BB.stringUtf8 ("(get-value (" ++ symsStr ++ "))")
    rawBs <- SMTB.command (Smt.ctxSolver ctx) cmd
    let raw = LBS.unpack rawBs
        parsed = parseGetValuePairs raw
        symMap = HM.fromList [(T.unpack (F.symbolSafeText s), s) | s <- syms]
        pairs =
            [ (sym, formatSmtVal val)
            | (k, val) <- parsed
            , Just sym <- [HM.lookup k symMap]
            ]
    pure (pairs, raw)

-- | Minimal parser for Z3's @((x 0) (y (- 1)) (z #x7fffffffffffffff))@ reply.
parseGetValuePairs :: String -> [(String, String)]
parseGetValuePairs raw = case parseSExps (tokenize raw) of
    [SList entries] ->
        [ (k, renderSExp v)
        | SList [SAtom k, v] <- entries
        ]
    _ -> []

data SExp = SAtom !String | SList ![SExp]

tokenize :: String -> [String]
tokenize = go
  where
    go [] = []
    go (c : cs)
        | isSpace c = go cs
        | c == '(' = "(" : go cs
        | c == ')' = ")" : go cs
        | otherwise =
            let (tok, rest) = break (\x -> isSpace x || x == '(' || x == ')') (c : cs)
             in tok : go rest

parseSExps :: [String] -> [SExp]
parseSExps [] = []
parseSExps toks = case parseOne toks of
    Just (e, rest) -> e : parseSExps rest
    Nothing -> []
  where
    parseOne [] = Nothing
    parseOne (")" : _) = Nothing
    parseOne ("(" : rest) = parseList [] rest
    parseOne (a : rest) = Just (SAtom a, rest)

    parseList acc [] = Just (SList (reverse acc), [])
    parseList acc (")" : rest) = Just (SList (reverse acc), rest)
    parseList acc rest = case parseOne rest of
        Just (e, rest') -> parseList (e : acc) rest'
        Nothing -> Just (SList (reverse acc), rest)

renderSExp :: SExp -> String
renderSExp = \case
    SAtom s -> s
    SList [SAtom "-", SAtom n] -> "-" ++ n
    SList xs -> "(" ++ intercalate " " (map renderSExp xs) ++ ")"

formatSmtVal :: String -> String
formatSmtVal ('#' : 'x' : hex) = case readHex hex of
    [(u :: Integer, "")] ->
        let signed = if u >= 0x8000000000000000 then u - 0x10000000000000000 else u
         in show signed ++ " (#x" ++ hex ++ ")"
    _ -> "#x" ++ hex
formatSmtVal s = s

-- | Solve a @liquid-fixpoint@ NNF Horn query via "Language.Fixpoint.Horn.Solve".
solveHornFixpoint :: RefinedPluginOpts -> H.TagQuery -> IO ChcResult
solveHornFixpoint opts query =
    ( do
        ensureZ3OnPath opts
        let cfg =
                (makeFixpointConfig opts)
                    { FC.eliminate = FC.Some
                    , FC.scrape = FC.Both
                    , FC.explicitKvars = True
                    }
        res <- HornSolve.solve cfg query
        case F.resStatus res of
            F.Safe _ ->
                let solLines =
                        [ F.showpp kv ++ " := " ++ F.showpp e
                        | (kv, e) <- HM.toList (F.resSolution res)
                        ]
                 in pure (ChcSafe (unlines solLines))
            F.Unsafe _ errs ->
                let msgs = [F.showpp tag | (_, tag) <- errs]
                 in pure (ChcUnsafe (intercalate "; " (filter (not . null) msgs)))
            F.Crash _ msg ->
                pure (ChcError msg)
    )
        `catch` (\(e :: SomeException) -> pure (ChcError (displayException e)))

-- | Standard Liquid Types arithmetic qualifiers for Horn KVar synthesis.
defaultIntQualifiers :: [F.Qualifier]
defaultIntQualifiers =
    [ mkQ1 "GeZero" (F.PAtom F.Ge v (eInt 0))
    , mkQ1 "GtZero" (F.PAtom F.Gt v (eInt 0))
    , mkQ1 "LeZero" (F.PAtom F.Le v (eInt 0))
    , mkQ1 "NeZero" (F.PAtom F.Ne v (eInt 0))
    , mkQ2 "GeVar" (F.PAtom F.Ge v a)
    , mkQ2 "GtVar" (F.PAtom F.Gt v a)
    , mkQ2 "LeVar" (F.PAtom F.Le v a)
    , mkQ2 "LtVar" (F.PAtom F.Lt v a)
    , mkQ2 "EqVar" (F.PAtom F.Eq v a)
    , mkQ3 "GeSum" (F.PAtom F.Ge v (F.EBin F.Plus a b))
    , mkQ3 "EqSum" (F.PAtom F.Eq v (F.EBin F.Plus a b))
    ]
  where
    vSym = F.symbol ("v" :: String)
    aSym = F.symbol ("a" :: String)
    bSym = F.symbol ("b" :: String)
    v = F.EVar vSym
    a = F.EVar aSym
    b = F.EVar bSym
    pos = F.dummyPos "dependent-refined"
    mkQ1 nm p = F.mkQ nm [(vSym, F.intSort)] p pos
    mkQ2 nm p = F.mkQ nm [(vSym, F.intSort), (aSym, F.intSort)] p pos
    mkQ3 nm p = F.mkQ nm [(vSym, F.intSort), (aSym, F.intSort), (bSym, F.intSort)] p pos
