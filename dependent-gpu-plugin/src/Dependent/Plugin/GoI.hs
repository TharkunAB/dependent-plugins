{-# LANGUAGE LambdaCase #-}

{- |
Module      : Dependent.Plugin.GoI
Description : GHC Core-to-Core plugin offloading logical %L functions to GPU GoI / INets
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Core-to-Core plugin intercepting calls to 'Dependent.GoI.runViaGoI',
'Dependent.GoI.runViaGoIBatch', 'Dependent.GoI.runViaGoIWith', and
'Dependent.GoI.runViaGoIBatchWith', validating that the @%L@ function sits
inside the total logical subset, compiling it at compile time into a static
serialized 'Data.GPU.INet.Compile.FProg', and rewriting the call to
'Dependent.GoI.runCompiledGoI' / 'Dependent.GoI.runCompiledGoIBatch' with
zero runtime re-compilation and zero 'UnivCo'.

Enable with:

@
{-# LANGUAGE LogicalTypes #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.GoI #-}
@
-}
module Dependent.Plugin.GoI (
    plugin,
    GoIPluginOpts (..),
    defaultGoIPluginOpts,
    parseGoIPluginOpts,
) where

import Control.Monad (when)
import Data.GPU.GoI (serializeFProg)
import Data.GPU.INet.Compile (CombTier, FProg (..), classifyProgTier)
import Dependent.Plugin.GoI.Translate (
    GoIPluginOpts (..),
    defaultGoIPluginOpts,
    parseGoIPluginOpts,
    translateCoreFunctionToFProg,
 )
import GHC.Iface.Env (lookupOrig)
import GHC.Plugins hiding ((<>))
import GHC.Tc.Utils.Env (lookupGlobal)
import GHC.Tc.Utils.Monad (initIfaceLoad)
import GHC.Types.TyThing (tyThingId)
import GHC.Unit.Finder (FindResult (..), findImportedModule, runFinderM)

-- | GHC Core-to-Core plugin compiling @Dependent.GoI.runViaGoI*@ call sites at compile time.
plugin :: Plugin
plugin =
    defaultPlugin
        { installCoreToDos = \rawOpts todos ->
            case parseGoIPluginOpts rawOpts of
                Left err ->
                    liftIO $ throwGhcExceptionIO $ ProgramError ("Dependent.Plugin.GoI: " ++ err)
                Right opts ->
                    pure (CoreDoPluginPass "Dependent.Plugin.GoI" (runGoIPluginPass opts) : todos)
        , pluginRecompile = flagRecompile
        }

data ResolvedTargets = ResolvedTargets
    { rtUnpackProg :: !Id
    , rtRunCompiledOne :: !Id
    , rtRunCompiledBatch :: !Id
    , rtDefaultConfig :: !Id
    , rtRunCompiledBoolOne :: !Id
    , rtRunCompiledBoolBatch :: !Id
    , rtRunCompiledNatOne :: !Id
    , rtRunCompiledNatBatch :: !Id
    }

lookupDependentGoIId :: HscEnv -> Module -> String -> CoreM Id
lookupDependentGoIId hscEnv modGoI occ = liftIO $ do
    nm <- initIfaceLoad hscEnv (lookupOrig modGoI (mkVarOcc occ))
    tyThingId <$> lookupGlobal hscEnv nm

resolveTargets :: CoreM (Maybe ResolvedTargets)
resolveTargets = do
    hscEnv <- getHscEnv
    fr <- liftIO $ runFinderM $ findImportedModule hscEnv LookupUser (mkModuleName "Dependent.GoI") NoPkgQual
    case fr of
        Found _ modGoI -> do
            uProg <- lookupDependentGoIId hscEnv modGoI "unpackGoIProg"
            rOne <- lookupDependentGoIId hscEnv modGoI "runCompiledGoI"
            rBatch <- lookupDependentGoIId hscEnv modGoI "runCompiledGoIBatch"
            dCfg <- lookupDependentGoIId hscEnv modGoI "defaultPluginGoIConfig"
            rBOne <- lookupDependentGoIId hscEnv modGoI "runCompiledGoIBool"
            rBBatch <- lookupDependentGoIId hscEnv modGoI "runCompiledGoIBoolBatch"
            rNOne <- lookupDependentGoIId hscEnv modGoI "runCompiledGoINat"
            rNBatch <- lookupDependentGoIId hscEnv modGoI "runCompiledGoINatBatch"
            pure (Just (ResolvedTargets uProg rOne rBatch dCfg rBOne rBBatch rNOne rNBatch))
        _ -> pure Nothing

isDependentGoIMod :: Id -> Bool
isDependentGoIMod v =
    case nameModule_maybe (idName v) of
        Just m -> moduleNameString (moduleName m) == "Dependent.GoI"
        Nothing -> False

runGoIPluginPass :: GoIPluginOpts -> ModGuts -> CoreM ModGuts
runGoIPluginPass opts guts = do
    mTargets <- resolveTargets
    case mTargets of
        Nothing -> pure guts
        Just targets -> do
            let topBinds = mkVarEnv (flattenBinds (mg_binds guts))
            binds' <- mapM (rewriteBind opts targets topBinds) (mg_binds guts)
            pure guts{mg_binds = binds'}

rewriteBind :: GoIPluginOpts -> ResolvedTargets -> IdEnv CoreExpr -> CoreBind -> CoreM CoreBind
rewriteBind opts targets topBinds (NonRec b e) = NonRec b <$> rewriteExpr opts targets topBinds e
rewriteBind opts targets topBinds (Rec bs) =
    Rec <$> mapM (\(b, e) -> (b,) <$> rewriteExpr opts targets topBinds e) bs

rewriteExpr :: GoIPluginOpts -> ResolvedTargets -> IdEnv CoreExpr -> CoreExpr -> CoreM CoreExpr
rewriteExpr opts targets topBinds expr = case expr of
    App _ _ -> do
        let (hd0, args) = collectArgs expr
            hd = case hd0 of Tick _ e -> e; e -> e
        case hd of
            Var v
                | isDependentGoIMod v ->
                    case occNameString (getOccName v) of
                        "runViaGoI" -> rewriteOffload False False opts targets topBinds args
                        "runViaGoIBatch" -> rewriteOffload True False opts targets topBinds args
                        "runViaGoIWith" -> rewriteOffload False True opts targets topBinds args
                        "runViaGoIBatchWith" -> rewriteOffload True True opts targets topBinds args
                        "runViaGoILBool" -> rewriteMonoOffload (rtRunCompiledBoolOne targets) False opts targets topBinds args
                        "runViaGoILBoolWith" -> rewriteMonoOffload (rtRunCompiledBoolOne targets) True opts targets topBinds args
                        "runViaGoILBoolBatchWith" -> rewriteMonoOffload (rtRunCompiledBoolBatch targets) True opts targets topBinds args
                        "runViaGoILNat" -> rewriteMonoOffload (rtRunCompiledNatOne targets) False opts targets topBinds args
                        "runViaGoILNatWith" -> rewriteMonoOffload (rtRunCompiledNatOne targets) True opts targets topBinds args
                        "runViaGoILNatBatchWith" -> rewriteMonoOffload (rtRunCompiledNatBatch targets) True opts targets topBinds args
                        _ -> defaultApp
            _ -> defaultApp
      where
        defaultApp = do
            let App f a = expr
            App <$> rewriteExpr opts targets topBinds f <*> rewriteExpr opts targets topBinds a
    Lam b e -> Lam b <$> rewriteExpr opts targets topBinds e
    Let (NonRec b r) body -> do
        r' <- rewriteExpr opts targets topBinds r
        body' <- rewriteExpr opts targets (extendVarEnv topBinds b r) body
        pure (Let (NonRec b r') body')
    Let (Rec bs) body -> do
        let env' = extendVarEnvList topBinds bs
        bs' <- mapM (\(b, e) -> (b,) <$> rewriteExpr opts targets env' e) bs
        body' <- rewriteExpr opts targets env' body
        pure (Let (Rec bs') body')
    Case sc b ty alts ->
        Case
            <$> rewriteExpr opts targets topBinds sc
            <*> pure b
            <*> pure ty
            <*> mapM (\(Alt con bs rhs) -> Alt con bs <$> rewriteExpr opts targets topBinds rhs) alts
    Cast e co -> Cast <$> rewriteExpr opts targets topBinds e <*> pure co
    Tick t e -> Tick t <$> rewriteExpr opts targets topBinds e
    other -> pure other

rewriteOffload ::
    Bool ->
    Bool ->
    GoIPluginOpts ->
    ResolvedTargets ->
    IdEnv CoreExpr ->
    [CoreExpr] ->
    CoreM CoreExpr
rewriteOffload isBatch hasCfg opts targets topBinds rawArgs = do
    -- Shape without cfg: [@a, @b, dA, dB, fn, (optional arg/extra...)]
    -- Shape with cfg:    [@a, @b, dA, dB, cfg, fn, (optional arg/extra...)]
    let dispatchId = if isBatch then rtRunCompiledBatch targets else rtRunCompiledOne targets
    case (hasCfg, rawArgs) of
        (False, tyA : tyB : dA : dB : fnExpr : restArgs) -> do
            strExpr <- compileFnToCoreString opts targets topBinds fnExpr
            rest' <- mapM (rewriteExpr opts targets topBinds) restArgs
            let cfgExpr = Var (rtDefaultConfig targets)
            pure (mkCoreApps (Var dispatchId) (tyA : tyB : dA : dB : cfgExpr : strExpr : rest'))
        (True, tyA : tyB : dA : dB : cfgExpr : fnExpr : restArgs) -> do
            strExpr <- compileFnToCoreString opts targets topBinds fnExpr
            cfg' <- rewriteExpr opts targets topBinds cfgExpr
            rest' <- mapM (rewriteExpr opts targets topBinds) restArgs
            pure (mkCoreApps (Var dispatchId) (tyA : tyB : dA : dB : cfg' : strExpr : rest'))
        _ ->
            liftIO
                $ throwGhcExceptionIO
                $ ProgramError
                    ( "Dependent.Plugin.GoI: expected a saturated function argument at "
                        ++ (if isBatch then "runViaGoIBatch" else "runViaGoI")
                        ++ (if hasCfg then "With" else "")
                        ++ " call site"
                    )

rewriteMonoOffload ::
    Id ->
    Bool ->
    GoIPluginOpts ->
    ResolvedTargets ->
    IdEnv CoreExpr ->
    [CoreExpr] ->
    CoreM CoreExpr
rewriteMonoOffload dispatchId hasCfg opts targets topBinds rawArgs =
    case (hasCfg, rawArgs) of
        (False, fnExpr : restArgs) -> do
            strExpr <- compileFnToCoreString opts targets topBinds fnExpr
            rest' <- mapM (rewriteExpr opts targets topBinds) restArgs
            let cfgExpr = Var (rtDefaultConfig targets)
            pure (mkCoreApps (Var dispatchId) (cfgExpr : strExpr : rest'))
        (True, cfgExpr : fnExpr : restArgs) -> do
            strExpr <- compileFnToCoreString opts targets topBinds fnExpr
            cfg' <- rewriteExpr opts targets topBinds cfgExpr
            rest' <- mapM (rewriteExpr opts targets topBinds) restArgs
            pure (mkCoreApps (Var dispatchId) (cfg' : strExpr : rest'))
        _ ->
            liftIO
                $ throwGhcExceptionIO
                $ ProgramError "Dependent.Plugin.GoI: expected a saturated logical %L function argument"

compileFnToCoreString :: GoIPluginOpts -> ResolvedTargets -> IdEnv CoreExpr -> CoreExpr -> CoreM CoreExpr
compileFnToCoreString opts targets topBinds fnExpr =
    case translateCoreFunctionToFProg opts topBinds fnExpr of
        Left err ->
            liftIO
                $ throwGhcExceptionIO
                $ ProgramError ("Dependent.Plugin.GoI: failed to compile offloaded %L function: " ++ err)
        Right fp@(FProg defs _) -> do
            let ser = serializeFProg fp
                tier :: CombTier
                tier = classifyProgTier fp
            when (gpoTrace opts) $
                putMsgS
                    ( "[Dependent.Plugin.GoI] compiled offloaded %L function: defs="
                        ++ show (length defs)
                        ++ ", tier="
                        ++ show tier
                        ++ ", bytes="
                        ++ show (length ser)
                    )
            pure (App (Var (rtUnpackProg targets)) (Lit (LitString (bytesFS (mkFastString ser)))))
