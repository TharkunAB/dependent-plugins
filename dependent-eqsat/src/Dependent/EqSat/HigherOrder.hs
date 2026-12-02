{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE LambdaCase #-}

{- | Higher-order equality saturation for Dependent Haskell types using
"Data.CFTA.SlottedEGraph" (PLDI 2025 Slotted E-Graphs).

Handles binder-bearing GHC @Type@s that first-order e-graphs cannot share
cleanly:
  * 'ForAllTy' (@forall (a :: k). ...@)
  * 'DepFunTy' (@foreach (x :: T) -> ...@)
  * 'FunTy' (@A -> B@)
  * Single-branch lambda families / type-level lambdas (beta & eta reduction)

First-order algebraic laws (Givens, closed type-family axioms, and @EqSatLaw@
witnesses) are translated to declarative 'slottedRewrite' rules that fire
directly inside binder bodies without variable capture or alpha-renaming
overhead.
-}
module Dependent.EqSat.HigherOrder (
    HOSym (..),
    hasHigherOrderBinder,
    proveHigherOrderSlotted,
) where

import Data.Hashable (Hashable)
import Data.Map.Strict qualified as Map
import Data.Word (Word64)
import GHC.Generics (Generic)

import Data.CFTA.SlottedEGraph (
    Slot (..),
    SlottedEGraph,
    SlottedLimits (..),
    SlottedPattern (..),
    SlottedRule (..),
    SlottedTerm (..),
    addSlottedTerm,
    applyBetaStep,
    applyEtaStep,
    emptySlottedEGraph,
    equivalentApplied,
    saturateSlotted,
    slottedRewrite,
 )

import GHC.Core.TyCo.Rep (TyLit (..), Type (..))
import GHC.Plugins hiding ((<>))
import GHC.Types.Unique (getKey)

type UKey = Word64

uKey :: (Uniquable a) => a -> UKey
uKey = getKey . getUnique

-- | Symbol vocabulary for slotted higher-order GHC @Type@ terms.
data HOSym
    = HOSymTyCon !UKey !Int
    | HOSymTermApp !UKey
    | HOSymApp
    | HOSymFun
    | HOSymForAll
    | HOSymDepFun
    | HOSymLam
    | HOSymLit !String
    deriving (Eq, Ord, Show, Generic)

instance Hashable HOSym

-- | Test whether a GHC @Type@ contains any higher-order binder ('ForAllTy', 'DepFunTy', 'FunTy').
hasHigherOrderBinder :: Type -> Bool
hasHigherOrderBinder ty0 = case coreFullView ty0 of
    ForAllTy{} -> True
    DepFunTy{} -> True
    FunTy{} -> True
    TyConApp _ args -> any hasHigherOrderBinder args
    AppTy f a -> hasHigherOrderBinder f || hasHigherOrderBinder a
    TermAppTy _ a -> hasHigherOrderBinder a
    CastTy inner _ -> hasHigherOrderBinder inner
    _ -> False

data TransState = TransState
    { tsFreeSlots :: !(Map.Map UKey Slot)
    , tsNextSlot :: !Int
    }

initTransState :: TransState
initTransState = TransState Map.empty 1

allocSlot :: TransState -> (Slot, TransState)
allocSlot st = (Slot (tsNextSlot st), st{tsNextSlot = tsNextSlot st + 1})

getFreeSlot :: UKey -> TransState -> (Slot, TransState)
getFreeSlot k st = case Map.lookup k (tsFreeSlots st) of
    Just s -> (s, st)
    Nothing ->
        let (s, st') = allocSlot st
         in (s, st'{tsFreeSlots = Map.insert k s (tsFreeSlots st')})

litTag :: TyLit -> String
litTag = \case
    NumTyLit n -> "n:" ++ show n
    StrTyLit fs -> "s:" ++ unpackFS fs
    CharTyLit c -> "c:" ++ [c]
    other -> "o:" ++ showSDocUnsafe (ppr other)

translateHO :: Map.Map UKey Slot -> TransState -> Type -> Maybe (SlottedTerm HOSym, TransState)
translateHO bound st0 ty0 = case coreFullView ty0 of
    CastTy inner kco
        | isReflCo kco -> translateHO bound st0 inner
        | otherwise -> Nothing
    TyVarTy tv -> case Map.lookup (uKey tv) bound of
        Just s -> Just (STVar s, st0)
        Nothing ->
            let (s, st1) = getFreeSlot (uKey tv) st0
             in Just (STVar s, st1)
    TermVarTy v -> case Map.lookup (uKey v) bound of
        Just s -> Just (STVar s, st0)
        Nothing ->
            let (s, st1) = getFreeSlot (uKey v) st0
             in Just (STVar s, st1)
    LitTy lit -> Just (STApp (HOSymLit (litTag lit)) [], st0)
    TermAppTy f arg -> do
        (argT, st1) <- translateHO bound st0 arg
        Just (STApp (HOSymTermApp (uKey f)) [argT], st1)
    AppTy f a -> do
        (fT, st1) <- translateHO bound st0 f
        (aT, st2) <- translateHO bound st1 a
        Just (STApp HOSymApp [fT, aT], st2)
    TyConApp tc args -> do
        (argTs, st1) <- translateMany (translateHO bound) st0 args
        Just (STApp (HOSymTyCon (uKey tc) (length args)) argTs, st1)
    FunTy{ft_arg = a, ft_res = r} -> do
        (aT, st1) <- translateHO bound st0 a
        (rT, st2) <- translateHO bound st1 r
        Just (STApp HOSymFun [aT, rT], st2)
    ForAllTy _ b body -> do
        let bv = binderVar b
        (kT, st1) <- translateHO bound st0 (varType bv)
        let (bSlot, st2) = allocSlot st1
            bound' = Map.insert (uKey bv) bSlot bound
        (bodyT, st3) <- translateHO bound' st2 body
        Just (STBind HOSymForAll bSlot [kT] bodyT, st3)
    DepFunTy _ bv body -> do
        (kT, st1) <- translateHO bound st0 (varType bv)
        let (bSlot, st2) = allocSlot st1
            bound' = Map.insert (uKey bv) bSlot bound
        (bodyT, st3) <- translateHO bound' st2 body
        Just (STBind HOSymDepFun bSlot [kT] bodyT, st3)
    _ -> Nothing

translateMany :: (s -> a -> Maybe (b, s)) -> s -> [a] -> Maybe ([b], s)
translateMany _ st [] = Just ([], st)
translateMany f st (x : xs) = do
    (y, st1) <- f st x
    (ys, st2) <- translateMany f st1 xs
    Just (y : ys, st2)

translateHOPat :: VarSet -> Type -> Maybe (SlottedPattern () HOSym)
translateHOPat patVars ty0 = case coreFullView ty0 of
    CastTy inner kco
        | isReflCo kco -> translateHOPat patVars inner
        | otherwise -> Nothing
    TyVarTy tv
        | tv `elemVarSet` patVars -> Just (SPVar ("p_" ++ show (uKey tv)))
        | otherwise -> Nothing
    TermVarTy v
        | v `elemVarSet` patVars -> Just (SPVar ("p_" ++ show (uKey v)))
        | otherwise -> Nothing
    LitTy lit -> Just (SPApp (HOSymLit (litTag lit)) [])
    TermAppTy f arg -> (\a -> SPApp (HOSymTermApp (uKey f)) [a]) <$> translateHOPat patVars arg
    AppTy f a -> (\fp ap -> SPApp HOSymApp [fp, ap]) <$> translateHOPat patVars f <*> translateHOPat patVars a
    TyConApp tc args -> SPApp (HOSymTyCon (uKey tc) (length args)) <$> traverse (translateHOPat patVars) args
    _ -> Nothing

{- | Attempt to prove two higher-order GHC @Type@s equivalent using
"Data.CFTA.SlottedEGraph" under beta/eta rules and the given quantified
equational laws @[(patVars, lhs, rhs)]@.
-}
proveHigherOrderSlotted ::
    SlottedLimits ->
    [([Var], Type, Type)] ->
    Type ->
    Type ->
    Bool
proveHigherOrderSlotted limits rawLaws lhsTy rhsTy =
    case translateHO Map.empty initTransState lhsTy of
        Nothing -> False
        Just (tL, st1) -> case translateHO Map.empty st1 rhsTy of
            Nothing -> False
            Just (tR, _) ->
                let (aL, g1) = addSlottedTerm tL (emptySlottedEGraph :: SlottedEGraph () HOSym)
                    (aR, g2) = addSlottedTerm tR g1
                    hoRules =
                        [ SlottedRule (applyBetaStep HOSymApp HOSymLam)
                        , SlottedRule (applyEtaStep HOSymApp HOSymLam)
                        ]
                            ++ concatMap compileLaw rawLaws
                    (g3, _) = saturateSlotted limits hoRules g2
                 in equivalentApplied g3 aL aR
  where
    compileLaw (pvs, l, r) =
        let pset = mkVarSet pvs
         in case (translateHOPat pset l, translateHOPat pset r) of
                (Just pL, Just pR) ->
                    let fwd = [slottedRewrite pL pR | not (isSPVar pL)]
                        bwd = [slottedRewrite pR pL | not (isSPVar pR)]
                     in fwd ++ bwd
                _ -> []
    isSPVar (SPVar _) = True
    isSPVar _ = False
