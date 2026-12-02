{-# LANGUAGE LambdaCase #-}

{- |
Module      : Dependent.Plugin.Refined.TypeEval
Description : Pure typeEvalPlugin for Boolean and refinement predicate algebra
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Layer 2 of "Dependent.Plugin.Refined": pure, deterministic syntactic reduction
for the type-level predicate algebra (@And@, @Or@, @Not@, @Imp@, @Sub@). Runs
without invoking Z3 and emits lint-validated nominal coercions.
-}
module Dependent.Plugin.Refined.TypeEval (
    refinedTypeEvalPlugin,
) where

import Control.Monad (when)
import System.IO (hPutStrLn, stderr)

import Dependent.Plugin.Refined.Smt (RefinedPluginOpts (..))

import GHC.Core.TyCo.Compare (eqType)
import GHC.Core.TyCo.Rep (UnivCoProvenance (..))
import GHC.Plugins hiding (msg, (<>))

{- Note [Pure typeEvalPlugin predicate algebra]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC's typeEvalPlugin hook runs during type-family reduction whenever a
saturated family application has no matching native type instance. All rules
implemented here are pure, terminating Boolean and reflexivity identities
requiring zero SMT calls and zero deferred obligations:

  * And p 'True  ==> p
  * And p 'False ==> 'False
  * And p p      ==> p
  * Or  p 'True  ==> 'True
  * Or  p 'False ==> p
  * Or  p p      ==> p
  * Not (Not p)  ==> p
  * Imp p 'True  ==> 'True
  * Imp p p      ==> 'True
  * Sub a p p    ==> 'True

Left-ground cases (And 'True p, Not 'True, Imp 'False p, etc.) are already
reduced natively by the type instances in Dependent.Refined.Primitives.
-}

-- | Build the Layer 2 pure @typeEvalPlugin@.
refinedTypeEvalPlugin :: RefinedPluginOpts -> TypeEvalPlugin
refinedTypeEvalPlugin opts =
    TypeEvalPlugin
        { typeEvalPluginInit = \_ -> pure opts
        , typeEvalPluginStep = refinedEvalStep
        , typeEvalPluginStop = \_ -> pure ()
        }

refinedEvalStep :: RefinedPluginOpts -> TypeEvalCtx -> Type -> IO TypeEvalResult
refinedEvalStep opts _ctx lhs =
    case splitTyConApp_maybe (coreFullView lhs) of
        Just (famTc, args)
            | Just origin <- nameModule_maybe (tyConName famTc)
            , moduleNameString (moduleName origin) == "Dependent.Refined.Primitives" ->
                case reducePredicateAlgebra (occNameString (nameOccName (tyConName famTc))) args of
                    Nothing -> pure TypeEvalNoRewrite
                    Just rhs -> do
                        let co = mkUnivCo (PluginProv "dependent-refined-eval") [] Nominal lhs rhs
                        when (optTrace opts)
                            $ hPutStrLn stderr
                            $ "[Refined.TypeEval] "
                                ++ showSDocUnsafe (ppr lhs <+> text "==>" <+> ppr rhs)
                        pure (TypeEvalRewriteTo co rhs)
        _ -> pure TypeEvalNoRewrite

reducePredicateAlgebra :: String -> [Type] -> Maybe Type
reducePredicateAlgebra occ args = case (occ, args) of
    ("And", [a, b])
        | isPromTrue b -> Just a
        | isPromFalse b -> Just falseTy
        | a `eqType` b -> Just a
    ("Or", [a, b])
        | isPromTrue b -> Just trueTy
        | isPromFalse b -> Just a
        | a `eqType` b -> Just a
    ("Not", [a])
        | Just (innerTc, [innerArg]) <- splitTyConApp_maybe (coreFullView a)
        , isPrimFamily innerTc "Not" ->
            Just innerArg
    ("Imp", [a, b])
        | isPromTrue b -> Just trueTy
        | a `eqType` b -> Just trueTy
    ("Sub", [_aTy, p, q])
        | p `eqType` q -> Just trueTy
    _ -> Nothing
  where
    trueTy = mkTyConTy promotedTrueDataCon
    falseTy = mkTyConTy promotedFalseDataCon

    isPromTrue ty = case splitTyConApp_maybe (coreFullView ty) of
        Just (tc, []) -> tc == promotedTrueDataCon
        _ -> False

    isPromFalse ty = case splitTyConApp_maybe (coreFullView ty) of
        Just (tc, []) -> tc == promotedFalseDataCon
        _ -> False

    isPrimFamily tc expected =
        occNameString (nameOccName (tyConName tc)) == expected
            && maybe False ((== "Dependent.Refined.Primitives") . moduleNameString . moduleName) (nameModule_maybe (tyConName tc))
