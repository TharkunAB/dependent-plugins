{- |
Module      : Dependent.Plugin.Productivity
Description : Check finite observations of local lazy streams
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

A Core plugin for explicit local productivity checks on closed stream
producers. It checks the optimized program and reports the result for
this compilation.
-}
module Dependent.Plugin.Productivity (plugin) where

import Control.Monad (forM_, guard, unless)

import GHC.Core.Multiplicity (scaledThing)
import GHC.Core.TyCo.Compare (eqType, eqTypes)
import GHC.Driver.Backend (backendWritesFiles)
import GHC.Plugins

-- | Which observations must terminate.
data Observation = Spine | Whole

-- | Request a check with @spine:name@ or @whole:name@.
plugin :: Plugin
plugin =
    defaultPlugin
        { driverPlugin = \args env -> do
            unless (null args || backendWritesFiles (backend (hsc_dflags env))) $
                throwGhcExceptionIO (ProgramError "Productivity checking requires object code generation")
            pure env
        , installCoreToDos = \args passes -> pure $ case args of
            [] -> passes
            _ -> passes ++ [CoreDoPluginPass "Check local productivity" (checkRequests args)]
        }

-- | Keep the result local to this compiler invocation.
checkRequests :: [CommandLineOption] -> ModGuts -> CoreM ModGuts
checkRequests args guts = do
    hsc_env <- getHscEnv
    let plugins = map paPlugin (pluginsWithArgs (hsc_plugins hsc_env))
    unless
        ( all hasDefaultLatePlugin plugins
            && length (filter (not . hasDefaultCorePlugin) plugins) == 1
        )
        $ liftIO
        $ throwGhcExceptionIO
        $ ProgramError "Productivity checking requires an unmodified Core pipeline"
    rules <- initRuleEnv guts
    stripped <-
        liftIO $
            visibleUnloadedSourceRuleHeads
                hsc_env
                (\_ _ -> True) -- The rules of each module count.
                True
                (mg_module guts)
                (mg_hsc_src guts)
                (re_visible_orphs rules)
    let rewritten v = idName v `elemNameSet` stripped || not (null (getRules rules v))
        entries = flattenBinds (mg_binds guts)
        locals = mkVarEnv entries
        core_names = mkNameEnv [(idName v, v) | (v, _) <- entries]
        check arg = case break (== ':') arg of
            ("spine", ':' : occ) -> checkBinding Spine occ
            ("whole", ':' : occ) -> checkBinding Whole occ
            _ -> Left "expected spine:name or whole:name"
        checkBinding mode occ = do
            -- An optimized binder with the same spelling can have a different Name.
            let source = lookupGRE (mg_rdr_env guts) (LookupOccName (mkVarOcc occ) SameNameSpace)
            name <- case [greName gre | gre <- source, isLocalGRE gre] of
                [n] -> Right n
                _ -> Left "expected one local top-level source binding"
            root <- case lookupNameEnv core_names name of
                Just v -> Right v
                Nothing -> Left "source binding has no surviving Core definition"
            verify mode rewritten locals root
    forM_ args $ \arg -> case check arg of
        Right () -> putMsgS ("Productivity checked: " ++ arg)
        Left reason ->
            liftIO
                $ throwGhcExceptionIO
                $ ProgramError ("Productivity could not be checked for " ++ arg ++ ": " ++ reason)
    pure guts

{- Note [Productivity is an observation check]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
This pass checks closed producers of lazy cells. It does not record a
totality verdict. In particular, an infinite stream does not supply a
finite total argument for an inductive eliminator or proof erasure.

Each checked body either aliases another local producer or exposes a
cell before its delayed tail. Follow both kinds of edge. Only aliases
can make an observation do work without exposing a cell. An acyclic
alias graph gives a finite path to the next cell from every reachable
producer. Whole mode also checks the lazy head before promising its
observation. Spine mode never demands the head.

Check the final ordinary Core fragment. Unsupported shapes stay
unproved. The pass neither changes the program nor publishes evidence
that a client could use across a module boundary.
-}

-- | Inspect the reachable producers and reject cycles with no cell.
verify :: Observation -> (Id -> Bool) -> IdEnv CoreExpr -> Id -> Either String ()
verify mode rewritten locals root = do
    dc <- case streamConstructor domain of
        Just con -> Right con
        Nothing -> Left "expected an ordinary lazy Bool and tail constructor"
    walk dc emptyVarSet emptyVarSet root
  where
    domain = idType root

    walk dc seen aliases v
        | v `elemVarSet` aliases = Left "cycle can recur without exposing a cell"
        | v `elemVarSet` seen = Right ()
        | rewritten v = Left ("rewrite rule for " ++ getOccString v)
        | not (eqType (idType v) domain) = Left "producer type changes"
        | Just rhs <- lookupVarEnv locals v = do
            (guarded, next) <- inspect dc False rhs
            let aliases' = if guarded then emptyVarSet else extendVarSet aliases v
            walk dc (extendVarSet seen v) aliases' next
        | otherwise = Left ("cannot inspect producer " ++ getOccString v)

    inspect dc guarded = \case
        Tick _ expr -> inspect dc guarded expr
        Var next -> Right (guarded, next)
        expr
            | (Var con, args) <- collectArgs expr
            , isDataConWorkId_maybe con == Just dc
            , (tys, [hd, tl]) <- span isTypeArg args
            , length tys == length (dataConUnivTyVars dc)
            , not (isTyCoArg hd || isTyCoArg tl)
            , eqType (exprType expr) domain -> do
                case mode of
                    Spine -> Right ()
                    Whole -> checkHead emptyVarSet hd
                inspect dc True tl
        _ -> Left "expected a local alias or a cell with a delayed producer tail"

    checkHead seen = \case
        Tick _ expr -> checkHead seen expr
        Var hd
            | hd == dataConWorkId trueDataCon || hd == dataConWorkId falseDataCon -> Right ()
            | not (hd `elemVarSet` seen)
            , not (rewritten hd)
            , Just rhs <- lookupVarEnv locals hd ->
                checkHead (extendVarSet seen hd) rhs
        _ -> Left "could not verify the Bool head"

-- | Verify the exact lazy representation of a stream cell.
streamConstructor :: Type -> Maybe DataCon
streamConstructor ty = do
    (tc, args) <- splitTyConApp_maybe ty
    guard (isVanillaAlgTyCon tc && not (isNewTyCon tc) && isLiftedTypeKind (typeKind ty))
    [dc] <- pure (tyConDataCons tc)
    guard (isVanillaDataCon dc && null (dataConRepArgBinders dc))
    guard
        ( not (any isBanged (dataConImplBangs dc))
            && not (any isMarkedStrict (dataConRepStrictness dc))
        )
    fields <- map scaledThing <$> dataConInstOrigArgTys_maybe dc args
    rep_fields <- map scaledThing <$> dataConInstArgTys_maybe dc args
    guard (eqTypes fields [boolTy, ty] && eqTypes rep_fields fields)
    case dataConOrigArgTys dc of
        source_head : _ ->
            guard (not (tc `elementOfUniqSet` tyConsOfType (scaledThing source_head)))
        _ -> Nothing
    pure dc
