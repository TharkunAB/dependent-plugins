-- | Machine integer and natural number operations used in termination proofs.
module Dependent.Plugin.Refined.NumericRank (
    NumberDomain,
    numberDomain,
    numberBounds,
    numberLiteral,
    numberCall,
    applyNumberOp,
) where

import Control.Monad (guard)
import Dependent.Plugin.Refined.Smt (eInt)
import GHC.Builtin.Modules (gHC_CLASSES, gHC_INTERNAL_NUM_NATURAL, mkGhcInternalModule)
import GHC.Core.TyCo.Compare (eqType)
import GHC.Platform (Platform, platformMaxInt, platformMinInt)
import GHC.Plugins
import Language.Fixpoint.Types qualified as F

-- | The number representation of a ranked Core value.
data NumberDomain = MachineInt | NaturalNumber

-- | The operation and its exact operand domain.
data NumberOp = Arithmetic NumberDomain F.Bop | Comparison F.Brel

-- | Recognize the wired-in numeric types.
numberDomain :: Type -> Maybe NumberDomain
numberDomain ty
    | eqType ty intTy = Just MachineInt
    | eqType ty naturalTy = Just NaturalNumber
    | otherwise = Nothing

-- | Valid inputs to a ranking query on the target platform.
numberBounds :: Platform -> NumberDomain -> F.Expr -> [F.Expr]
numberBounds platform MachineInt x =
    [F.PAtom F.Ge x (eInt (platformMinInt platform)), F.PAtom F.Le x (eInt (platformMaxInt platform))]
numberBounds _ NaturalNumber x = [F.PAtom F.Ge x (eInt 0)]

-- | Check the method dictionary before using the primitive numeric semantics.
canonicalDictionary :: NumberDomain -> String -> Id -> Bool
canonicalDictionary domain cls dict =
    isGlobalId dict
        && getOccString dict == "$f" ++ cls ++ suffix
        && nameModule_maybe (idName dict) == Just owner
  where
    (suffix, comparisonModule) = case domain of
        MachineInt -> ("Int", gHC_CLASSES)
        NaturalNumber -> ("Natural", gHC_INTERNAL_NUM_NATURAL)
    owner = if cls == "Num" then numModule else comparisonModule

-- | The defining module of the numeric class in the boot library.
numModule :: Module
numModule = mkGhcInternalModule (fsLit "GHC.Internal.Num")

-- | Decode a boxed literal or a literal converted by the standard instance.
numberLiteral :: Platform -> Id -> [CoreExpr] -> Maybe Integer
numberLiteral platform fn args = case args of
    [Lit (LitNumber LitNumInt n)] | isDataConWorkId_maybe fn == Just intDataCon -> Just n
    [Lit (LitNumber LitNumWord n)] | isDataConWorkId_maybe fn == Just naturalNSDataCon -> Just n
    [Type ty, Var dict, arg] -> do
        guard (nameModule_maybe (idName fn) == Just numModule && getOccString fn == "fromInteger")
        domain <- numberDomain ty
        guard (canonicalDictionary domain "Num" dict)
        (Var con, [Lit (LitNumber LitNumInt n)]) <- pure (collectArgs arg)
        guard (isDataConWorkId_maybe con == Just integerISDataCon)
        case domain of
            NaturalNumber -> n <$ guard (n >= 0)
            MachineInt -> pure (lo + (n - lo) `mod` (platformMaxInt platform - lo + 1))
    _ -> Nothing
  where
    lo = platformMinInt platform

-- | Recognize saturated binary calls with standard arithmetic semantics.
numberCall :: Id -> [CoreExpr] -> Maybe (NumberOp, CoreExpr, CoreExpr)
numberCall fn args = do
    guard (isGlobalId fn)
    owner <- nameModule_maybe (idName fn)
    let name = getOccString fn
    case args of
        [Type ty, Var dict, a, b] -> do
            domain <- numberDomain ty
            guard (eqType (exprType a) ty && eqType (exprType b) ty)
            (cls, op) <- lookup name (methods domain)
            guard (owner == (if cls == "Num" then numModule else gHC_CLASSES))
            guard (canonicalDictionary domain cls dict)
            pure (op, a, b)
        [a, b]
            | owner == gHC_INTERNAL_NUM_NATURAL
            , all (eqType naturalTy . exprType) [a, b] -> do
                op <- lookup name naturalOps
                pure (op, a, b)
        _ -> Nothing
  where
    methods d =
        [("+", ("Num", Arithmetic d F.Plus)), ("-", ("Num", Arithmetic d F.Minus)), ("*", ("Num", Arithmetic d F.Times))]
            ++ [(name, (cls, Comparison rel)) | (name, cls, rel) <- relations]
    relations = [("<", "Ord", F.Lt), ("<=", "Ord", F.Le), (">", "Ord", F.Gt), (">=", "Ord", F.Ge), ("==", "Eq", F.Eq), ("/=", "Eq", F.Ne)]
    naturalOps =
        [("naturalAdd", Arithmetic NaturalNumber F.Plus), ("naturalSubThrow", Arithmetic NaturalNumber F.Minus), ("naturalMul", Arithmetic NaturalNumber F.Times)]
            ++ [(name, Comparison rel) | (name, rel) <- [("naturalLt", F.Lt), ("naturalLe", F.Le), ("naturalGt", F.Gt), ("naturalGe", F.Ge), ("naturalEq", F.Eq), ("naturalNe", F.Ne)]]

{- Note [Numeric ranks]
~~~~~~~~~~~~~~~~~~~~~~~
Use mathematical integers for ranking. Machine addition, subtraction and
multiplication wrap into the signed range of the target. For Natural
subtraction, prove that the left operand is at least the right operand
under the branch guards. Check this even on branches without recursion.
-}

-- | Translate an operation and return the conditions required for evaluation.
applyNumberOp :: Platform -> NumberOp -> Maybe F.Expr -> Maybe F.Expr -> Maybe (Maybe F.Expr, [F.Expr])
applyNumberOp _ (Arithmetic NaturalNumber F.Minus) ma mb = do
    a <- ma
    b <- mb
    pure (Just (F.EBin F.Minus a b), [F.PAtom F.Ge a b])
applyNumberOp platform op ma mb = Just (binary <$> ma <*> mb, [])
  where
    binary = case op of
        Comparison rel -> F.PAtom rel
        Arithmetic NaturalNumber arith -> F.EBin arith
        Arithmetic MachineInt arith -> \a b ->
            let lo = platformMinInt platform
                modulus = platformMaxInt platform - lo + 1
                shifted = F.EBin F.Minus (F.EBin arith a b) (eInt lo)
             in F.EBin F.Plus (eInt lo) (F.EBin F.Mod shifted (eInt modulus))
