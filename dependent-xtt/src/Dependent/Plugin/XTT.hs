{-# LANGUAGE LambdaCase #-}

{- | GHC @typeEvalPlugin@ and @tcPlugin@ for Exact Type Theory (XTT) path
equality ("Dependent.XTT").

Install the plugin with @-fplugin=Dependent.Plugin.XTT@.

=== Responsibilities

1. __@typeEvalPlugin@__:
   * Evaluates 'Dependent.XTT.PathAt' boundary rules (@'I0@, @'I1@,
     @'ReflPath@, @'PairPath@) and 'Dependent.XTT.PathPAt' boundary rules
     (@'I0@, @'I1@, @'ReflPathP@, @'FromPath@, @'PairPathP@).
   * Evaluates 'Dependent.XTT.CoeI' regularity (@CoeI l r r x ==> x@ for any
     open line @l@ and open endpoint @r@) and structural line coercion on
     @ConstL@, @PairL@, @MaybeL@, and @ListL@.
   * Validates every rewrite through GHC's totality metadata
     ('tec_lookup_totality') before emitting a nominal @PluginProv@ coercion.

2. __@tcPlugin@__:
   * Discharges boundary-sensitive exactness / UIP ('Dependent.XTT.PathUip',
     'Dependent.XTT.PathPUip', and bare @[W] p ~# q@ on same-endpoint paths).
   * Discharges path transport ('Dependent.XTT.PathTransport' and bare
     @[W] lhs ~# rhs@ modulo in-scope Given 'Dependent.XTT.PathGiven'
     witnesses).
   * Discharges term-level line coercion ('Dependent.XTT.XttCoe') under
     regularity, constant lines, or Given type paths.

=== POPL 2006 moral contract

Before emitting any @UnivCo (PluginProv \"dependent-xtt-...\")@ coercion, both
the @typeEvalPlugin@ and the @tcPlugin@ inspect GHC totality metadata
('GHC.Types.Totality.TotalityInfo') on every function symbol referenced in the
involved terms. Functions with 'VerdictNotTotal' are always rejected. Under
@-fplugin-opt=Dependent.Plugin.XTT:strict-total@, every imported function
symbol must carry 'VerdictTotal'.
-}
module Dependent.Plugin.XTT (
    -- * GHC plugin entry point
    plugin,

    -- * Plugin configuration
    XttPluginOpts (..),
    TotalityPolicy (..),
    defaultXttPluginOpts,
    parseXttPluginOpts,
) where

import Control.Concurrent.MVar (readMVar)
import Control.Monad (when)
import Data.Char (isSpace)
import Data.List (isPrefixOf)
import System.IO (hPutStrLn, stderr)

import GHC.Core.Class (Class, classTyCon)
import GHC.Core.ConLike (ConLike (RealDataCon))
import GHC.Core.Predicate (EqRel (NomEq), Pred (ClassPred, EqPred), classifyPredType)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Rep (Type (..), UnivCoProvenance (..))
import GHC.Iface.Env (lookupOrig)
import GHC.Plugins hiding (TcPlugin, msg, (<>))
import GHC.Tc.Plugin (
    TcPluginM,
    findImportedModule,
    tcLookupClass,
    tcLookupDataCon,
    tcLookupTyCon,
    tcPluginIO,
    unsafeTcPluginTcM,
 )
import GHC.Tc.Types (
    TcGblEnv (..),
    TcM,
    TcPlugin (..),
    TcPluginSolveResult (..),
 )
import GHC.Tc.Types.Constraint (Ct, ctPred)
import GHC.Tc.Types.Evidence (EvBindsVar, EvTerm (..), evCoercion)
import GHC.Tc.Utils.Env (TyThing (AConLike, ATyCon, AnId), tcLookupGlobal, tcLookupIdMaybe)
import GHC.Tc.Utils.Monad (getGblEnv, tryTcDiscardingErrs)
import GHC.Types.Name.Cache (NameCache (nsNames), lookupOrigNameCache)
import GHC.Types.Totality (TotalityInfo (..), TotalityVerdict (..))
import GHC.Unit.Finder qualified as Finder

{- Note [XTT plugin architecture]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Dependent.Plugin.XTT combines two complementary GHC plugin hooks:

1. typeEvalPlugin (xttTypeEvalPlugin) intercepts stuck saturated applications
   of PathAt, PathPAt, and CoeI when native type-family equations do not apply.
   It evaluates interval boundary rules, constant path rules, CoeI regularity
   (CoeI l r r x ==> x), and structural line coercions on ConstL, PairL,
   MaybeL, and ListL.

2. tcPlugin (xttTcPlugin) discharges boundary-sensitive exactness (PathUip,
   PathPUip, and bare p ~# q on same-endpoint paths), path transport
   (PathTransport and bare p x ~# p y modulo PathGiven), and term-level line
   coercion (XttCoe).

Both hooks enforce the POPL 2006 moral contract: every promoted term function
referenced in a rewrite or constraint is checked via tec_lookup_totality (in
typeEvalPlugin) or totalityInfo (in tcPlugin).
-}

-- ---------------------------------------------------------------------------
-- Plugin options
-- ---------------------------------------------------------------------------

-- | Totality enforcement mode for the POPL 2006 moral reasoning gate.
data TotalityPolicy
    = -- | Reject 'VerdictNotTotal'; accept 'VerdictTotal' and 'TotalityUnchecked'.
      PolicyMoral
    | {- | Require 'VerdictTotal' on every imported function symbol in reduced
      or transported terms.
      -}
      PolicyStrictTotal
    deriving (Eq, Show)

-- | Parsed options for "Dependent.Plugin.XTT".
data XttPluginOpts = XttPluginOpts
    { optPolicy :: !TotalityPolicy
    , optAllowAssuming :: !Bool
    , optTrace :: !Bool
    }
    deriving (Eq, Show)

-- | Default plugin options: 'PolicyMoral', disallowing @TERMINATING@ assumptions.
defaultXttPluginOpts :: XttPluginOpts
defaultXttPluginOpts =
    XttPluginOpts
        { optPolicy = PolicyMoral
        , optAllowAssuming = False
        , optTrace = False
        }

-- | Parse @-fplugin-opt=Dependent.Plugin.XTT:<opt>@ flags.
parseXttPluginOpts :: [CommandLineOption] -> Either String XttPluginOpts
parseXttPluginOpts = foldl step (Right defaultXttPluginOpts)
  where
    step (Left err) _ = Left err
    step (Right opts) raw = case trim raw of
        "moral" -> Right opts{optPolicy = PolicyMoral}
        "strict-total" -> Right opts{optPolicy = PolicyStrictTotal}
        "allow-assuming" -> Right opts{optAllowAssuming = True}
        "trace" -> Right opts{optTrace = True}
        other ->
            Left $
                "Dependent.Plugin.XTT: unknown plugin option '"
                    ++ other
                    ++ "' (expected: moral, strict-total, allow-assuming, trace)"

    trim = dropWhile isSpace . reverse . dropWhile isSpace . reverse

-- ---------------------------------------------------------------------------
-- Plugin entry point
-- ---------------------------------------------------------------------------

-- | GHC plugin installing the XTT @typeEvalPlugin@ and @tcPlugin@.
plugin :: Plugin
plugin =
    defaultPlugin
        { typeEvalPlugin = \args -> Just (xttTypeEvalPlugin args)
        , tcPlugin = \args -> Just (xttTcPlugin args)
        , pluginRecompile = flagRecompile
        }

-- ---------------------------------------------------------------------------
-- Shared type-level helpers
-- ---------------------------------------------------------------------------

stripCasts :: Type -> Type
stripCasts ty = case coreFullView ty of
    CastTy t _ -> stripCasts t
    t -> t

mkPluginNominalCo :: String -> Type -> Type -> Coercion
mkPluginNominalCo prov lhs rhs = mkUnivCo (PluginProv prov) [] Nominal lhs rhs

castToTargetKind :: Type -> Type -> Type
castToTargetKind targetKind ty
    | typeKind ty `eqType` targetKind = ty
    | otherwise =
        mkCastTy ty (mkPluginNominalCo "dependent-xtt-eval-kind" (typeKind ty) targetKind)

castToLhsKind :: Type -> Type -> Type
castToLhsKind lhs = castToTargetKind (typeKind lhs)

-- ---------------------------------------------------------------------------
-- Part 1: typeEvalPlugin (PathAt, PathPAt, CoeI)
-- ---------------------------------------------------------------------------

data XttEvalEnv = XttEvalEnv
    { xeePathAtTc :: !(Maybe TyCon)
    , xeeEvalLineTc :: !(Maybe TyCon)
    , xeeI0Tc :: !(Maybe TyCon)
    , xeeI1Tc :: !(Maybe TyCon)
    , xeeReflPathTc :: !(Maybe TyCon)
    , xeePairPathTc :: !(Maybe TyCon)
    , xeeReflPathPTc :: !(Maybe TyCon)
    , xeeFromPathTc :: !(Maybe TyCon)
    , xeePairPathPTc :: !(Maybe TyCon)
    , xeeConstLTc :: !(Maybe TyCon)
    , xeePairLTc :: !(Maybe TyCon)
    , xeeMaybeLTc :: !(Maybe TyCon)
    , xeeListLTc :: !(Maybe TyCon)
    }

newtype XttEvalState = XttEvalState
    { xesOpts :: XttPluginOpts
    }

xttTypeEvalPlugin :: [CommandLineOption] -> TypeEvalPlugin
xttTypeEvalPlugin args =
    TypeEvalPlugin
        { typeEvalPluginInit = initXttEval args
        , typeEvalPluginStep = stepXttEval
        , typeEvalPluginStop = \_ -> pure ()
        }

initXttEval :: [CommandLineOption] -> HscEnv -> IO XttEvalState
initXttEval args _hscEnv = do
    opts <- case parseXttPluginOpts args of
        Right o -> pure o
        Left err -> fail err
    pure (XttEvalState opts)

lookupXttEvalEnv :: HscEnv -> Module -> IO XttEvalEnv
lookupXttEvalEnv hscEnv xttMod = do
    let primMod = mkModule (moduleUnit xttMod) (mkModuleName "Dependent.XTT.Primitives")
    XttEvalEnv
        <$> lookupEvalTyCon hscEnv xttMod "PathAt"
        <*> lookupEvalTyCon hscEnv xttMod "EvalLine"
        <*> lookupEvalPromDataCon hscEnv primMod "I0"
        <*> lookupEvalPromDataCon hscEnv primMod "I1"
        <*> lookupEvalPromDataCon hscEnv xttMod "ReflPath"
        <*> lookupEvalPromDataCon hscEnv xttMod "PairPath"
        <*> lookupEvalPromDataCon hscEnv xttMod "ReflPathP"
        <*> lookupEvalPromDataCon hscEnv xttMod "FromPath"
        <*> lookupEvalPromDataCon hscEnv xttMod "PairPathP"
        <*> lookupEvalTyCon hscEnv xttMod "ConstL"
        <*> lookupEvalTyCon hscEnv xttMod "PairL"
        <*> lookupEvalTyCon hscEnv xttMod "MaybeL"
        <*> lookupEvalTyCon hscEnv xttMod "ListL"

matchesMaybeTc :: Maybe TyCon -> TyCon -> Bool
matchesMaybeTc (Just a) b = a == b
matchesMaybeTc Nothing _ = False

lookupEvalTyCon :: HscEnv -> Module -> String -> IO (Maybe TyCon)
lookupEvalTyCon hscEnv mdl occStr = do
    nc <- readMVar (nsNames (hsc_NC hscEnv))
    case lookupOrigNameCache nc mdl (mkTcOcc occStr) of
        Nothing -> pure Nothing
        Just nm -> do
            mbThing <- lookupType hscEnv nm
            pure $ case mbThing of
                Just (ATyCon tc) -> Just tc
                _ -> Nothing

lookupEvalPromDataCon :: HscEnv -> Module -> String -> IO (Maybe TyCon)
lookupEvalPromDataCon hscEnv mdl occStr = do
    nc <- readMVar (nsNames (hsc_NC hscEnv))
    case lookupOrigNameCache nc mdl (mkDataOcc occStr) of
        Nothing -> pure Nothing
        Just nm -> do
            mbThing <- lookupType hscEnv nm
            pure $ case mbThing of
                Just (AConLike (RealDataCon dc)) -> Just (promoteDataCon dc)
                _ -> Nothing

stepXttEval :: XttEvalState -> TypeEvalCtx -> Type -> IO TypeEvalResult
stepXttEval st ctx ty = case splitTyConApp_maybe (coreFullView ty) of
    Just (tc, args)
        | Just xttMod <- nameModule_maybe (tyConName tc)
        , moduleNameString (moduleName xttMod) == "Dependent.XTT" ->
            case occNameString (nameOccName (tyConName tc)) of
                "PathAt" -> do
                    env <- lookupXttEvalEnv (tec_hsc_env ctx) xttMod
                    reducePathAt st ctx env tc ty args
                "PathPAt" -> do
                    env <- lookupXttEvalEnv (tec_hsc_env ctx) xttMod
                    reducePathPAt st ctx env tc ty args
                "CoeI" -> do
                    env <- lookupXttEvalEnv (tec_hsc_env ctx) xttMod
                    reduceCoeI st ctx env tc ty args
                _ -> pure TypeEvalNoRewrite
    _ -> pure TypeEvalNoRewrite

reducePathAt ::
    XttEvalState ->
    TypeEvalCtx ->
    XttEvalEnv ->
    TyCon ->
    Type ->
    [Type] ->
    IO TypeEvalResult
reducePathAt st ctx env pathAtTc lhs [aTy, xTy, yTy, pTy, iTy] =
    checkTypesTotalityIO (xesOpts st) ctx [aTy, xTy, yTy, pTy, iTy] >>= \case
        Left err -> do
            traceIO (xesOpts st) ("typeEvalPlugin PathAt totality rejected: " ++ err)
            pure TypeEvalNoRewrite
        Right () -> case splitTyConApp_maybe (stripCasts iTy) of
            Just (itc, [])
                | matchesMaybeTc (xeeI0Tc env) itc ->
                    emitEvalRewrite st "PathAt @I0" "dependent-xtt-eval-pathat-i0" lhs (castToLhsKind lhs xTy)
                | matchesMaybeTc (xeeI1Tc env) itc ->
                    emitEvalRewrite st "PathAt @I1" "dependent-xtt-eval-pathat-i1" lhs (castToLhsKind lhs yTy)
            _ -> case splitTyConApp_maybe (stripCasts pTy) of
                Just (ptc, _)
                    | matchesMaybeTc (xeeReflPathTc env) ptc ->
                        emitEvalRewrite st "PathAt ReflPath" "dependent-xtt-eval-pathat-refl" lhs (castToLhsKind lhs xTy)
                Just (ptc, [pa, pb, x1, y1, x2, y2, p1, p2])
                    | matchesMaybeTc (xeePairPathTc env) ptc -> do
                        let at1 = mkTyConApp pathAtTc [pa, x1, x2, p1, iTy]
                            at2 = mkTyConApp pathAtTc [pb, y1, y2, p2, iTy]
                            pairProm = promoteDataCon (tupleDataCon Boxed 2)
                            rhs = mkTyConApp pairProm [pa, pb, at1, at2]
                        emitEvalRewrite st "PathAt PairPath" "dependent-xtt-eval-pathat-pair" lhs (castToLhsKind lhs rhs)
                _ -> pure TypeEvalNoRewrite
reducePathAt _ _ _ _ _ _ = pure TypeEvalNoRewrite

reducePathPAt ::
    XttEvalState ->
    TypeEvalCtx ->
    XttEvalEnv ->
    TyCon ->
    Type ->
    [Type] ->
    IO TypeEvalResult
reducePathPAt st ctx env pathPAtTc lhs [lTy, xTy, yTy, pTy, iTy] =
    checkTypesTotalityIO (xesOpts st) ctx [lTy, xTy, yTy, pTy, iTy] >>= \case
        Left err -> do
            traceIO (xesOpts st) ("typeEvalPlugin PathPAt totality rejected: " ++ err)
            pure TypeEvalNoRewrite
        Right () -> case splitTyConApp_maybe (stripCasts iTy) of
            Just (itc, [])
                | matchesMaybeTc (xeeI0Tc env) itc ->
                    emitEvalRewrite st "PathPAt @I0" "dependent-xtt-eval-pathpat-i0" lhs (castToLhsKind lhs xTy)
                | matchesMaybeTc (xeeI1Tc env) itc ->
                    emitEvalRewrite st "PathPAt @I1" "dependent-xtt-eval-pathpat-i1" lhs (castToLhsKind lhs yTy)
            _ -> case splitTyConApp_maybe (stripCasts pTy) of
                Just (ptc, _)
                    | matchesMaybeTc (xeeReflPathPTc env) ptc ->
                        emitEvalRewrite st "PathPAt ReflPathP" "dependent-xtt-eval-pathpat-refl" lhs (castToLhsKind lhs xTy)
                Just (ptc, [pa, px, py, innerP])
                    | matchesMaybeTc (xeeFromPathTc env) ptc
                    , Just pathAtTc <- xeePathAtTc env -> do
                        let rhs = mkTyConApp pathAtTc [pa, px, py, innerP, iTy]
                        emitEvalRewrite st "PathPAt FromPath" "dependent-xtt-eval-pathpat-frompath" lhs (castToLhsKind lhs rhs)
                Just (ptc, [l1, l2, x1, y1, x2, y2, p1, p2])
                    | matchesMaybeTc (xeePairPathPTc env) ptc
                    , Just evalLineTc <- xeeEvalLineTc env -> do
                        let at1 = mkTyConApp pathPAtTc [l1, x1, x2, p1, iTy]
                            at2 = mkTyConApp pathPAtTc [l2, y1, y2, p2, iTy]
                            k1 = mkTyConApp evalLineTc [l1, iTy]
                            k2 = mkTyConApp evalLineTc [l2, iTy]
                            pairProm = promoteDataCon (tupleDataCon Boxed 2)
                            rhs = mkTyConApp pairProm [k1, k2, at1, at2]
                        emitEvalRewrite st "PathPAt PairPathP" "dependent-xtt-eval-pathpat-pair" lhs (castToLhsKind lhs rhs)
                _ -> pure TypeEvalNoRewrite
reducePathPAt _ _ _ _ _ _ = pure TypeEvalNoRewrite

reduceCoeI ::
    XttEvalState ->
    TypeEvalCtx ->
    XttEvalEnv ->
    TyCon ->
    Type ->
    [Type] ->
    IO TypeEvalResult
reduceCoeI st ctx env coeITc lhs [lTy, rTy, r'Ty, xTy] =
    checkTypesTotalityIO (xesOpts st) ctx [lTy, rTy, r'Ty, xTy] >>= \case
        Left err -> do
            traceIO (xesOpts st) ("typeEvalPlugin CoeI totality rejected: " ++ err)
            pure TypeEvalNoRewrite
        Right () ->
            if stripCasts rTy `eqType` stripCasts r'Ty
                then emitEvalRewrite st "CoeI regularity" "dependent-xtt-eval-coei-refl" lhs (castToLhsKind lhs xTy)
                else case splitTyConApp_maybe (coreFullView lTy) of
                    Just (ltc, [_a])
                        | matchesMaybeTc (xeeConstLTc env) ltc ->
                            emitEvalRewrite st "CoeI ConstL" "dependent-xtt-eval-coei-const" lhs (castToLhsKind lhs xTy)
                    Just (ltc, [l1, l2])
                        | matchesMaybeTc (xeePairLTc env) ltc
                        , Just evalLineTc <- xeeEvalLineTc env
                        , Just (xtc, [_, _, x1, x2]) <- splitTyConApp_maybe (stripCasts xTy)
                        , xtc == promoteDataCon (tupleDataCon Boxed 2) -> do
                            let k1r = mkTyConApp evalLineTc [l1, rTy]
                                k2r = mkTyConApp evalLineTc [l2, rTy]
                                k1r' = mkTyConApp evalLineTc [l1, r'Ty]
                                k2r' = mkTyConApp evalLineTc [l2, r'Ty]
                                c1 = mkTyConApp coeITc [l1, rTy, r'Ty, castToTargetKind k1r x1]
                                c2 = mkTyConApp coeITc [l2, rTy, r'Ty, castToTargetKind k2r x2]
                                rhs = mkTyConApp xtc [k1r', k2r', c1, c2]
                            emitEvalRewrite st "CoeI PairL" "dependent-xtt-eval-coei-pair" lhs (castToLhsKind lhs rhs)
                    Just (ltc, [l1])
                        | matchesMaybeTc (xeeMaybeLTc env) ltc
                        , Just evalLineTc <- xeeEvalLineTc env -> case splitTyConApp_maybe (stripCasts xTy) of
                            Just (xtc, [_])
                                | xtc == promoteDataCon nothingDataCon -> do
                                    let k1r' = mkTyConApp evalLineTc [l1, r'Ty]
                                        rhs = mkTyConApp xtc [k1r']
                                    emitEvalRewrite st "CoeI MaybeL Nothing" "dependent-xtt-eval-coei-maybe-nothing" lhs (castToLhsKind lhs rhs)
                            Just (xtc, [_, x1])
                                | xtc == promoteDataCon justDataCon -> do
                                    let k1r = mkTyConApp evalLineTc [l1, rTy]
                                        k1r' = mkTyConApp evalLineTc [l1, r'Ty]
                                        c1 = mkTyConApp coeITc [l1, rTy, r'Ty, castToTargetKind k1r x1]
                                        rhs = mkTyConApp xtc [k1r', c1]
                                    emitEvalRewrite st "CoeI MaybeL Just" "dependent-xtt-eval-coei-maybe-just" lhs (castToLhsKind lhs rhs)
                            _ -> pure TypeEvalNoRewrite
                    Just (ltc, [l1])
                        | matchesMaybeTc (xeeListLTc env) ltc
                        , Just evalLineTc <- xeeEvalLineTc env -> case splitTyConApp_maybe (stripCasts xTy) of
                            Just (xtc, [_])
                                | xtc == promoteDataCon nilDataCon -> do
                                    let k1r' = mkTyConApp evalLineTc [l1, r'Ty]
                                        rhs = mkTyConApp xtc [k1r']
                                    emitEvalRewrite st "CoeI ListL Nil" "dependent-xtt-eval-coei-list-nil" lhs (castToLhsKind lhs rhs)
                            Just (xtc, [_, h, t])
                                | xtc == promoteDataCon consDataCon -> do
                                    let k1r = mkTyConApp evalLineTc [l1, rTy]
                                        k1r' = mkTyConApp evalLineTc [l1, r'Ty]
                                        klr = mkTyConApp evalLineTc [lTy, rTy]
                                        ch = mkTyConApp coeITc [l1, rTy, r'Ty, castToTargetKind k1r h]
                                        ct_ = mkTyConApp coeITc [lTy, rTy, r'Ty, castToTargetKind klr t]
                                        ct' = castToTargetKind (mkListTy k1r') ct_
                                        rhs = mkTyConApp xtc [k1r', ch, ct']
                                    emitEvalRewrite st "CoeI ListL Cons" "dependent-xtt-eval-coei-list-cons" lhs (castToLhsKind lhs rhs)
                            _ -> pure TypeEvalNoRewrite
                    _ -> pure TypeEvalNoRewrite
reduceCoeI _ _ _ _ _ _ = pure TypeEvalNoRewrite

emitEvalRewrite ::
    XttEvalState ->
    String ->
    String ->
    Type ->
    Type ->
    IO TypeEvalResult
emitEvalRewrite st label prov lhs rhs = do
    traceIO (xesOpts st) $
        "typeEvalPlugin "
            ++ label
            ++ ": "
            ++ showSDocUnsafe (ppr lhs)
            ++ " ==> "
            ++ showSDocUnsafe (ppr rhs)
    pure (TypeEvalRewriteTo (mkPluginNominalCo prov lhs rhs) rhs)

-- ---------------------------------------------------------------------------
-- Part 2: tcPlugin (boundary-sensitive exactness / UIP, transport, XttCoe)
-- ---------------------------------------------------------------------------

data XttEnv = XttEnv
    { xePathTc :: !TyCon
    , xePathPTc :: !TyCon
    , xeEvalLineTc :: !TyCon
    , xeConstLTc :: !TyCon
    , xePairLTc :: !TyCon
    , xeMaybeLTc :: !TyCon
    , xeListLTc :: !TyCon
    , xeFunLTc :: !TyCon
    , xeEndpointsLTc :: !TyCon
    , xeGivenCls :: !Class
    , xeTransCls :: !Class
    , xeCoeCls :: !Class
    , xeUipCls :: !Class
    , xePUipCls :: !Class
    , xeReflDc :: !DataCon
    }

data PluginState = PluginState
    { psOpts :: !XttPluginOpts
    , psEnv :: !(Maybe XttEnv)
    }

xttTcPlugin :: [CommandLineOption] -> TcPlugin
xttTcPlugin args =
    TcPlugin
        { tcPluginInit = initXttTc args
        , tcPluginSolve = solveXtt
        , tcPluginRewrite = \_ -> emptyUFM
        , tcPluginPostTc = \_ -> pure ()
        , tcPluginShutdown = \_ -> pure ()
        }

initXttTc :: [CommandLineOption] -> TcPluginM PluginState
initXttTc args = do
    opts <- case parseXttPluginOpts args of
        Right o -> pure o
        Left err -> fail err
    res <- findImportedModule (mkModuleName "Dependent.XTT") NoPkgQual
    mbEnv <- case res of
        Finder.Found _ xttMod -> do
            let eqMod = mkModule (stringToUnit "ghc-internal") (mkModuleName "GHC.Internal.Data.Type.Equality")
            pathTc <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc ":~>:")) >>= tcLookupTyCon
            pathPTc <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "PathP")) >>= tcLookupTyCon
            evalLineTc <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "EvalLine")) >>= tcLookupTyCon
            constLTc <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "ConstL")) >>= tcLookupTyCon
            pairLTc <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "PairL")) >>= tcLookupTyCon
            maybeLTc <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "MaybeL")) >>= tcLookupTyCon
            listLTc <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "ListL")) >>= tcLookupTyCon
            funLTc <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "FunL")) >>= tcLookupTyCon
            endpointsLTc <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "EndpointsL")) >>= tcLookupTyCon
            givenCls <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "PathGiven")) >>= tcLookupClass
            transCls <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "PathTransport")) >>= tcLookupClass
            coeCls <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "XttCoe")) >>= tcLookupClass
            uipCls <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "PathUip")) >>= tcLookupClass
            pUipCls <- unsafeTcPluginTcM (lookupOrig xttMod (mkTcOcc "PathPUip")) >>= tcLookupClass
            reflDc <- unsafeTcPluginTcM (lookupOrig eqMod (mkDataOcc "Refl")) >>= tcLookupDataCon
            pure $
                Just
                    ( XttEnv
                        pathTc
                        pathPTc
                        evalLineTc
                        constLTc
                        pairLTc
                        maybeLTc
                        listLTc
                        funLTc
                        endpointsLTc
                        givenCls
                        transCls
                        coeCls
                        uipCls
                        pUipCls
                        reflDc
                    )
        _ -> pure Nothing
    pure (PluginState opts mbEnv)

data GivenPath = MkGivenPath
    { gpCarrier :: !Type
    , gpLhs :: !Type
    , gpRhs :: !Type
    }

solveXtt :: PluginState -> EvBindsVar -> [Ct] -> [Ct] -> TcPluginM TcPluginSolveResult
solveXtt _ _ _ [] = pure (TcPluginOk [] [])
solveXtt st _ givens wanteds = case psEnv st of
    Nothing -> pure (TcPluginOk [] [])
    Just env -> do
        let rawGivens = harvestGivenPaths env givens
        validGivens <- filterM (isGivenTotal st) rawGivens
        solved <- fmap concat (traverse (trySolveWanted st env validGivens) wanteds)
        pure (TcPluginOk solved [])

harvestGivenPaths :: XttEnv -> [Ct] -> [GivenPath]
harvestGivenPaths env = foldr step []
  where
    step ct acc = case classifyPredType (ctPred ct) of
        ClassPred cls [aTy, xTy, yTy]
            | cls == xeGivenCls env ->
                MkGivenPath aTy xTy yTy : acc
        _ -> acc

isGivenTotal :: PluginState -> GivenPath -> TcPluginM Bool
isGivenTotal st gp =
    checkTypesTotalityTc (psOpts st) [gpCarrier gp, gpLhs gp, gpRhs gp] >>= \case
        Right () -> pure True
        Left err -> do
            traceTcMsg st ("rejected Given PathGiven: " ++ err)
            pure False

trySolveWanted ::
    PluginState ->
    XttEnv ->
    [GivenPath] ->
    Ct ->
    TcPluginM [(EvTerm, Ct)]
trySolveWanted st env givens ct = case classifyPredType (ctPred ct) of
    ClassPred cls [aTy, pTy, xTy, yTy]
        | cls == xeTransCls env ->
            if hasMatchingGiven givens aTy xTy yTy
                then
                    checkTypesTotalityTc (psOpts st) [aTy, pTy, xTy, yTy] >>= \case
                        Left err -> do
                            traceTcMsg st ("rejected PathTransport: " ++ err)
                            pure []
                        Right () -> do
                            let lhs = mkAppTy pTy xTy
                                rhs = mkAppTy pTy yTy
                                ev = mkDictFromRefl cls (xeReflDc env) [aTy, pTy, xTy, yTy] lhs rhs "dependent-xtt-transport"
                            traceTcMsg st ("solved PathTransport: " ++ showSDocUnsafe (ppr lhs <+> text "~" <+> ppr rhs))
                            pure [(ev, ct)]
                else pure []
    ClassPred cls [lTy, rTy, r'Ty]
        | cls == xeCoeCls env -> do
            let lhsTy = mkTyConApp (xeEvalLineTc env) [lTy, rTy]
                rhsTy = mkTyConApp (xeEvalLineTc env) [lTy, r'Ty]
                canSolve =
                    stripCasts rTy `eqType` stripCasts r'Ty
                        || isLineConstant env lTy
                        || hasMatchingGiven givens (typeKind lhsTy) lhsTy rhsTy
            if canSolve
                then
                    checkTypesTotalityTc (psOpts st) [lTy, rTy, r'Ty] >>= \case
                        Left err -> do
                            traceTcMsg st ("rejected XttCoe: " ++ err)
                            pure []
                        Right () -> do
                            let ev = mkDictFromRefl cls (xeReflDc env) [lTy, rTy, r'Ty] lhsTy rhsTy "dependent-xtt-coe"
                            traceTcMsg st ("solved XttCoe: " ++ showSDocUnsafe (ppr lhsTy <+> text "~" <+> ppr rhsTy))
                            pure [(ev, ct)]
                else pure []
    ClassPred cls [aTy, xTy, yTy, pTy, qTy]
        | cls == xeUipCls env ->
            checkTypesTotalityTc (psOpts st) [aTy, xTy, yTy, pTy, qTy] >>= \case
                Left err -> do
                    traceTcMsg st ("rejected PathUip: " ++ err)
                    pure []
                Right () -> do
                    let ev = mkDictFromRefl cls (xeReflDc env) [aTy, xTy, yTy, pTy, qTy] pTy qTy "dependent-xtt-uip"
                    traceTcMsg st ("solved PathUip: " ++ showSDocUnsafe (ppr pTy <+> text "~" <+> ppr qTy))
                    pure [(ev, ct)]
    ClassPred cls [lTy, xTy, yTy, pTy, qTy]
        | cls == xePUipCls env ->
            checkTypesTotalityTc (psOpts st) [lTy, xTy, yTy, pTy, qTy] >>= \case
                Left err -> do
                    traceTcMsg st ("rejected PathPUip: " ++ err)
                    pure []
                Right () -> do
                    let ev = mkDictFromRefl cls (xeReflDc env) [lTy, xTy, yTy, pTy, qTy] pTy qTy "dependent-xtt-puip"
                    traceTcMsg st ("solved PathPUip: " ++ showSDocUnsafe (ppr pTy <+> text "~" <+> ppr qTy))
                    pure [(ev, ct)]
    EqPred NomEq lhs rhs
        | not (lhs `eqType` rhs) -> trySolveBareEq st env givens ct lhs rhs
    _ -> pure []

trySolveBareEq ::
    PluginState ->
    XttEnv ->
    [GivenPath] ->
    Ct ->
    Type ->
    Type ->
    TcPluginM [(EvTerm, Ct)]
trySolveBareEq st env givens ct lhs rhs
    | samePathEndpoints env lhs rhs =
        checkTypesTotalityTc (psOpts st) [typeKind lhs, lhs, rhs] >>= \case
            Left err -> do
                traceTcMsg st ("rejected bare exactness: " ++ err)
                pure []
            Right () -> do
                let co = mkPluginNominalCo "dependent-xtt-exactness" lhs rhs
                traceTcMsg st ("solved bare exactness/UIP: " ++ showSDocUnsafe (ppr lhs <+> text "~#" <+> ppr rhs))
                pure [(evCoercion co, ct)]
    | not (null givens) && equalModuloGivens givens lhs rhs =
        checkTypesTotalityTc (psOpts st) [lhs, rhs] >>= \case
            Left err -> do
                traceTcMsg st ("rejected bare transport: " ++ err)
                pure []
            Right () -> do
                let co = mkPluginNominalCo "dependent-xtt-transport" lhs rhs
                traceTcMsg st ("solved bare transport: " ++ showSDocUnsafe (ppr lhs <+> text "~#" <+> ppr rhs))
                pure [(evCoercion co, ct)]
    | otherwise = pure []

{- | True iff @lhs@ and @rhs@ have the exact same @Path@ or @PathP@ type
(including matching endpoints — XTT boundary-sensitive exactness).
-}
samePathEndpoints :: XttEnv -> Type -> Type -> Bool
samePathEndpoints env lhs rhs =
    let kl = coreFullView (typeKind lhs)
        kr = coreFullView (typeKind rhs)
     in kl `eqType` kr && isPathOrPathP env kl

isPathOrPathP :: XttEnv -> Type -> Bool
isPathOrPathP env ty = case splitTyConApp_maybe ty of
    Just (tc, [_, _, _]) -> tc == xePathTc env || tc == xePathPTc env
    _ -> False

-- | True iff a syntactic line @l@ evaluates to the same type at @I0@ and @I1@.
isLineConstant :: XttEnv -> Type -> Bool
isLineConstant env lTy = case splitTyConApp_maybe (coreFullView lTy) of
    Just (tc, [_]) | tc == xeConstLTc env -> True
    Just (tc, [l1, l2])
        | tc == xePairLTc env || tc == xeFunLTc env ->
            isLineConstant env l1 && isLineConstant env l2
    Just (tc, [l1])
        | tc == xeMaybeLTc env || tc == xeListLTc env ->
            isLineConstant env l1
    Just (tc, [a, b])
        | tc == xeEndpointsLTc env ->
            a `eqType` b
    _ -> False

hasMatchingGiven :: [GivenPath] -> Type -> Type -> Type -> Bool
hasMatchingGiven givens aTy xTy yTy = any match givens
  where
    match g =
        gpCarrier g `eqType` aTy
            && ( (gpLhs g `eqType` xTy && gpRhs g `eqType` yTy)
                    || (gpLhs g `eqType` yTy && gpRhs g `eqType` xTy)
               )

-- | Structural equality modulo replacing any subterm matched by a Given 'GivenPath'.
equalModuloGivens :: [GivenPath] -> Type -> Type -> Bool
equalModuloGivens givens = go
  where
    go :: Type -> Type -> Bool
    go t1 t2
        | t1 `eqType` t2 = True
        | any (matchesPair t1 t2) givens = True
        | otherwise = case (coreFullView t1, coreFullView t2) of
            (AppTy f1 a1, AppTy f2 a2) -> go f1 f2 && go a1 a2
            (TermAppTy f1 a1, TermAppTy f2 a2) -> f1 == f2 && go a1 a2
            (TyConApp tc1 as1, TyConApp tc2 as2)
                | tc1 == tc2 && length as1 == length as2 ->
                    and (zipWith go as1 as2)
            (CastTy u1 _, u2) -> go u1 u2
            (u1, CastTy u2 _) -> go u1 u2
            _
                | Just (_, m1, _, a1, r1) <- splitFunTy_maybe t1
                , Just (_, m2, _, a2, r2) <- splitFunTy_maybe t2 ->
                    go m1 m2 && go a1 a2 && go r1 r2
            _ -> False

    matchesPair :: Type -> Type -> GivenPath -> Bool
    matchesPair t1 t2 g =
        (gpLhs g `eqType` t1 && gpRhs g `eqType` t2)
            || (gpLhs g `eqType` t2 && gpRhs g `eqType` t1)

mkDictFromRefl :: Class -> DataCon -> [Type] -> Type -> Type -> String -> EvTerm
mkDictFromRefl cls reflDc clsArgs lhs rhs prov =
    let k = typeKind lhs
        co = mkPluginNominalCo prov rhs lhs
        reflExpr = mkCoreConApps reflDc [Type k, Type lhs, Type rhs, Coercion co]
        dictDc = tyConSingleDataCon (classTyCon cls)
     in EvExpr (mkCoreConApps dictDc (map Type clsArgs ++ [reflExpr]))

-- ---------------------------------------------------------------------------
-- Totality checking (typeEvalPlugin IO via tec_lookup_totality + TcM via Id)
-- ---------------------------------------------------------------------------

checkTypesTotalityIO :: XttPluginOpts -> TypeEvalCtx -> [Type] -> IO (Either String ())
checkTypesTotalityIO _ _ [] = pure (Right ())
checkTypesTotalityIO opts ctx (t : ts) = do
    r <- checkTypeTotalityIO opts ctx t
    case r of
        Left err -> pure (Left err)
        Right () -> checkTypesTotalityIO opts ctx ts

checkTypeTotalityIO :: XttPluginOpts -> TypeEvalCtx -> Type -> IO (Either String ())
checkTypeTotalityIO opts ctx = walk
  where
    walk ty = case coreFullView ty of
        TermVarTy v -> checkNameTotalityIO opts ctx (idName v)
        TermAppTy f arg -> do
            r1 <- checkNameTotalityIO opts ctx (idName f)
            case r1 of
                Left err -> pure (Left err)
                Right () -> walk arg
        TyConApp tc args -> do
            rHead <-
                if isPromotedTermFamily tc
                    then checkPromotedTcTotalityIO opts ctx tc
                    else pure (Right ())
            case rHead of
                Left err -> pure (Left err)
                Right () -> walkMany args
        AppTy f a -> walkMany [f, a]
        FunTy _ ma mult a r -> walkMany [ma, mult, a, r]
        ForAllTy ma b r -> walkMany [ma, varType (binderVar b), r]
        DepFunTy _ b r -> walkMany [varType b, r]
        DepDictTy b r -> walkMany [varType b, r]
        ExistsTy _ tv r -> walkMany [tyVarKind tv, r]
        ClassAppTy sel is d x k -> do
            r1 <- checkNameTotalityIO opts ctx (idName sel)
            case r1 of
                Left err -> pure (Left err)
                Right () -> walkMany (is ++ [d, x, k])
        CastTy t _ -> walk t
        _ -> pure (Right ())

    walkMany [] = pure (Right ())
    walkMany (t : ts) = do
        r <- walk t
        case r of
            Left err -> pure (Left err)
            Right () -> walkMany ts

checkPromotedTcTotalityIO :: XttPluginOpts -> TypeEvalCtx -> TyCon -> IO (Either String ())
checkPromotedTcTotalityIO opts ctx tc = do
    let rawOcc = getOccString (tyConName tc)
        hscEnv = tec_hsc_env ctx
    mbModOcc <- case parseUImpName rawOcc of
        Just (unitStr, modStr, varOcc) ->
            pure (Just (mkModule (stringToUnit unitStr) (mkModuleName modStr), varOcc))
        Nothing ->
            pure (fmap (\m -> (m, cleanPromotedOcc rawOcc)) (nameModule_maybe (tyConName tc)))
    case mbModOcc of
        Nothing -> pure (Right ())
        Just (modl, varOcc) -> do
            names <- readMVar (nsNames (hsc_NC hscEnv))
            case lookupOrigNameCache names modl (mkVarOcc varOcc) of
                Just nm -> checkNameTotalityIO opts ctx nm
                Nothing -> pure (Right ())

checkNameTotalityIO :: XttPluginOpts -> TypeEvalCtx -> Name -> IO (Either String ())
checkNameTotalityIO opts ctx nm = do
    mbTot <- tec_lookup_totality ctx nm
    pure $ case mbTot of
        Nothing -> Right ()
        Just tot -> checkTotalityInfo opts nm tot

checkTypesTotalityTc :: XttPluginOpts -> [Type] -> TcPluginM (Either String ())
checkTypesTotalityTc _ [] = pure (Right ())
checkTypesTotalityTc opts (t : ts) = do
    r <- checkTypeTotalityTc opts t
    case r of
        Left err -> pure (Left err)
        Right () -> checkTypesTotalityTc opts ts

checkTypeTotalityTc :: XttPluginOpts -> Type -> TcPluginM (Either String ())
checkTypeTotalityTc opts ty0 = unsafeTcPluginTcM $ do
    tcg <- getGblEnv
    walk tcg ty0
  where
    walk :: TcGblEnv -> Type -> TcM (Either String ())
    walk tcg ty = case coreFullView ty of
        TermVarTy v -> pure (checkTotalityInfo opts (idName v) (totalityInfo (idInfo v)))
        TermAppTy f arg ->
            case checkTotalityInfo opts (idName f) (totalityInfo (idInfo f)) of
                Left err -> pure (Left err)
                Right () -> walk tcg arg
        TyConApp tc args -> do
            rHead <-
                if isPromotedTermFamily tc
                    then do
                        mbFn <- resolvePromotedFunId tcg tc
                        pure $ case mbFn of
                            Just fnId -> checkTotalityInfo opts (idName fnId) (totalityInfo (idInfo fnId))
                            Nothing -> Right ()
                    else pure (Right ())
            case rHead of
                Left err -> pure (Left err)
                Right () -> walkMany tcg args
        AppTy f a -> walkMany tcg [f, a]
        FunTy _ ma mult a r -> walkMany tcg [ma, mult, a, r]
        ForAllTy ma b r -> walkMany tcg [ma, varType (binderVar b), r]
        DepFunTy _ b r -> walkMany tcg [varType b, r]
        DepDictTy b r -> walkMany tcg [varType b, r]
        ExistsTy _ tv r -> walkMany tcg [tyVarKind tv, r]
        ClassAppTy sel is d x k ->
            case checkTotalityInfo opts (idName sel) (totalityInfo (idInfo sel)) of
                Left err -> pure (Left err)
                Right () -> walkMany tcg (is ++ [d, x, k])
        CastTy t _ -> walk tcg t
        _ -> pure (Right ())

    walkMany _ [] = pure (Right ())
    walkMany tcg (t : ts) = do
        r <- walk tcg t
        case r of
            Left err -> pure (Left err)
            Right () -> walkMany tcg ts

checkTotalityInfo :: XttPluginOpts -> Name -> TotalityInfo -> Either String ()
checkTotalityInfo opts nm = \case
    TotalityFun VerdictTotal -> Right ()
    TotalityFun (VerdictNotTotal reason culprit) ->
        Left
            ( showSDocUnsafe
                ( ppr nm
                    <+> text "is not total:"
                    <+> ppr (VerdictNotTotal reason culprit)
                )
            )
    TotalityFun (VerdictTotalAssuming ns)
        | optAllowAssuming opts -> Right ()
        | optPolicy opts == PolicyStrictTotal ->
            Left
                ( showSDocUnsafe
                    ( ppr nm
                        <+> text "depends on TERMINATING assumptions:"
                        <+> ppr (VerdictTotalAssuming ns)
                    )
                )
        | otherwise -> Right ()
    TotalityUnchecked
        | optPolicy opts == PolicyStrictTotal
        , isExternalName nm ->
            Left
                ( showSDocUnsafe
                    ( ppr nm
                        <+> text "has no recorded VerdictTotal under strict-total policy"
                    )
                )
        | otherwise -> Right ()
    _ -> Right ()

isPromotedTermFamily :: TyCon -> Bool
isPromotedTermFamily tc =
    let s = getOccString (tyConName tc)
     in "T:" `isPrefixOf` s || "U:" `isPrefixOf` s

cleanPromotedOcc :: String -> String
cleanPromotedOcc s
    | "U:@" `isPrefixOf` s = reverse (takeWhile (/= ':') (reverse s))
    | "U:" `isPrefixOf` s = drop 2 s
    | "T:" `isPrefixOf` s = drop 2 s
    | otherwise = s

parseUImpName :: String -> Maybe (String, String, String)
parseUImpName s
    | Just rest1 <- stripPref "U:@" s
    , (unitStr, ':' : rest2) <- break (== ':') rest1
    , (modStr, ':' : varOcc) <- break (== ':') rest2
    , not (null unitStr)
    , not (null modStr)
    , not (null varOcc) =
        Just (unitStr, modStr, varOcc)
    | otherwise = Nothing
  where
    stripPref p str
        | p `isPrefixOf` str = Just (drop (length p) str)
        | otherwise = Nothing

resolvePromotedFunId :: TcGblEnv -> TyCon -> TcM (Maybe Id)
resolvePromotedFunId tcg tc = do
    let rawOcc = getOccString (tyConName tc)
    case parseUImpName rawOcc of
        Just (unitStr, modStr, varOcc) ->
            lookupModuleFunId (mkModule (stringToUnit unitStr) (mkModuleName modStr)) varOcc
        Nothing -> do
            let varOcc = cleanPromotedOcc rawOcc
            case nameModule_maybe (tyConName tc) of
                Just defMod
                    | defMod /= tcg_mod tcg -> do
                        mbExt <- lookupModuleFunId defMod varOcc
                        case mbExt of
                            Just hit -> pure (Just hit)
                            Nothing -> lookupInRdrEnv tcg varOcc
                _ -> lookupInRdrEnv tcg varOcc

lookupModuleFunId :: Module -> String -> TcM (Maybe Id)
lookupModuleFunId mod0 occ = do
    nm <- lookupOrig mod0 (mkVarOcc occ)
    mbLocal <- tcLookupIdMaybe nm
    case mbLocal of
        Just i -> pure (Just i)
        Nothing -> do
            mbGlobal <- tryTcDiscardingErrs (pure Nothing) (Just <$> tcLookupGlobal nm)
            pure $ case mbGlobal of
                Just (AnId i) -> Just i
                _ -> Nothing

lookupInRdrEnv :: TcGblEnv -> String -> TcM (Maybe Id)
lookupInRdrEnv tcg occ =
    case lookupGRE (tcg_rdr_env tcg) (LookupRdrName (mkVarUnqual (fsLit occ)) SameNameSpace) of
        gre : _ -> do
            mbGlobal <- tryTcDiscardingErrs (pure Nothing) (Just <$> tcLookupGlobal (greName gre))
            pure $ case mbGlobal of
                Just (AnId i) -> Just i
                _ -> Nothing
        [] -> pure Nothing

traceIO :: XttPluginOpts -> String -> IO ()
traceIO opts msg =
    when (optTrace opts) $
        hPutStrLn stderr ("[XTT] " ++ msg)

traceTcMsg :: PluginState -> String -> TcPluginM ()
traceTcMsg st msg =
    tcPluginIO (traceIO (psOpts st) msg)

filterM :: (Monad m) => (a -> m Bool) -> [a] -> m [a]
filterM _ [] = pure []
filterM p (x : xs) = do
    ok <- p x
    rest <- filterM p xs
    pure (if ok then x : rest else rest)
