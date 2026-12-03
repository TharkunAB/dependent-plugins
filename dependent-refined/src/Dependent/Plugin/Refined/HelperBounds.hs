-- | Prove rank bounds for selected first-order helper bodies.
module Dependent.Plugin.Refined.HelperBounds (
    ConstructorRank,
    HelperBound,
    proveHelperBound,
    helperFacts,
) where

import Control.Monad (guard)
import Control.Monad.State.Strict (StateT, execStateT, gets, lift, modify')
import Data.List (find, nub)
import Data.Maybe (catMaybes)
import GHC.Core.TyCo.Compare (eqType, eqTypes)
import GHC.Plugins

import Dependent.Plugin.Refined.Smt (
    RefinedPluginOpts,
    SmtResult (SmtValid),
    checkValidityFixpoint,
    eInt,
    fixSym,
 )
import Language.Fixpoint.Types qualified as F

-- | The exact worker, its fields, and the affine rank of one constructor.
type ConstructorRank = (DataCon, [Type], Integer, [(Int, Integer)])

-- | A verified upper bound on the result rank.
data HelperBound = NonIncreasing | StrictWhenPositive

-- | Consequences of the bound for a finite total measured input.
helperFacts :: HelperBound -> F.Expr -> F.Expr -> [F.Expr]
helperFacts strength input output =
    [nonnegative output, F.PAtom F.Le output input] ++ case strength of
        NonIncreasing -> []
        StrictWhenPositive ->
            [F.PImp (F.PAtom F.Gt input (eInt 0)) (F.PAtom F.Lt output input)]

data Proof = Proof
    { remainingNodes :: !Int
    , proofVars :: ![(F.Symbol, F.Sort)]
    , callGoals :: ![F.Expr]
    , resultGoals :: ![F.Expr]
    }

type Check = StateT Proof Maybe

{- Note [Helper result bounds]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The caller supplies the actual Core of a previously verified total,
rule-free helper. Check its complete first-order body. A recursive call
must take a variable bound by an inspected constructor match (or an
alias of such a variable). Check that its measured input is nonnegative
and strictly smaller. These descent checks use only facts about the
input and constructor matches, without any recursive result facts.

For the result checks, use the bound as an induction hypothesis only
at these recursive calls. This is well-founded induction on the input
rank over finite total values. Check every return against the bound.
Both checks must succeed. In particular, proving that the helper is
total does not prove that its result is smaller.
-}

-- | Check a unary helper over one measured type and return its strongest proved bound.
proveHelperBound ::
    RefinedPluginOpts ->
    Type ->
    [ConstructorRank] ->
    (Integer -> [(Integer, F.Expr)] -> F.Expr) ->
    Id ->
    CoreExpr ->
    IO (Maybe HelperBound)
proveHelperBound opts domain constructors constructorRank fn rhs
    | ([arg], body) <- collectBinders rhs
    , isId arg
    , eqType (idType arg) domain
    , eqType (exprType body) domain = do
        weak <- verify NonIncreasing arg body
        if weak
            then do
                strong <- verify StrictWhenPositive arg body
                pure (Just (if strong then StrictWhenPositive else NonIncreasing))
            else pure Nothing
    | otherwise = pure Nothing
  where
    verify strength arg body = case prepare strength arg body of
        Nothing -> pure False
        Just proof -> do
            descending <- prove (proofVars proof) (callGoals proof)
            if descending then prove (proofVars proof) (resultGoals proof) else pure False

    prove _ [] = pure True
    prove vars goals = (== SmtValid) <$> checkValidityFixpoint opts vars [] [] [] (F.PAnd goals)

    prepare strength arg body =
        flip execStateT (Proof 256 [] [] []) $ do
            input <- freshRank
            let checkBody scope guards expr = do
                    spendNode
                    case expr of
                        Tick _ inner -> checkBody scope guards inner
                        Let (NonRec v (Var from)) inner | isId v -> do
                            value <- lift (lookupVarEnv scope from)
                            checkBody (extendVarEnv scope v value) guards inner
                        Case (Var scrut) binder _ alts
                            | isId binder
                            , eqType (idType scrut) domain -> do
                                lift (validateAlts constructors alts)
                                rank <- lift (lookupVarEnv scope scrut >>= id)
                                let scope' = extendVarEnv scope binder (Just rank)
                                mapM_ (checkAlt scope' guards rank) alts
                        _ -> do
                            (value, facts) <- checkValue scope guards expr
                            rank <- lift value
                            let obligation = under (facts ++ guards) (helperFacts strength input rank)
                            modify' (\st -> st{resultGoals = obligation : resultGoals st})

                checkAlt scope guards rank (Alt alt fields branch) = case alt of
                    DEFAULT -> checkBody scope guards branch
                    DataAlt dc -> do
                        (_, _, constant, terms) <- lift (find (matches dc) constructors)
                        outputs <- traverse bindField fields
                        let scope' = extendVarEnvList scope (zip fields outputs)
                        measured <- lift (applyRank constructorRank constant terms outputs)
                        let facts = F.PAtom F.Eq rank measured : map nonnegative (catMaybes outputs)
                        checkBody scope' (facts ++ guards) branch
                    _ -> lift Nothing

                checkValue scope guards expr = do
                    spendNode
                    case expr of
                        Tick _ inner -> checkValue scope guards inner
                        Var v | Just rank <- lookupVarEnv scope v -> pure (rank, [])
                        _
                            | (Var fun, args) <- collectArgs expr
                            , fun == fn
                            , [Var smaller] <- args -> do
                                rank <- lift (lookupVarEnv scope smaller >>= id)
                                let descent = under guards [nonnegative rank, F.PAtom F.Lt rank input]
                                modify' (\st -> st{callGoals = descent : callGoals st})
                                output <- freshRank
                                pure (Just output, helperFacts strength rank output)
                        _
                            | (Var fun, args) <- collectArgs expr
                            , Just dc <- isDataConWorkId_maybe fun
                            , Just (_, fields, constant, terms) <- find (matches dc) constructors
                            , eqType (exprType expr) domain -> do
                                let values = filter (not . isTyCoArg) args
                                guard (eqTypes (map exprType values) fields)
                                (outputs, facts) <- unzip <$> traverse (checkValue scope guards) values
                                rank <- lift (applyRank constructorRank constant terms outputs)
                                pure (Just rank, concat facts)
                        _ -> lift Nothing
            checkBody (unitVarEnv arg (Just input)) [nonnegative input] body

    bindField v
        | eqType (idType v) domain = Just <$> freshRank
        | otherwise = pure Nothing

    matches dc (con, _, _, _) = con == dc

-- | Check the exact fields and complete coverage of a constructor case.
validateAlts :: [ConstructorRank] -> [CoreAlt] -> Maybe ()
validateAlts constructors alts = do
    let explicit = [dc | Alt (DataAlt dc) _ _ <- alts]
        defaults = [() | Alt DEFAULT [] _ <- alts]
        fieldTypes dc = [tys | (con, tys, _, _) <- constructors, con == dc]
        valid (Alt DEFAULT fields _) = null fields
        valid (Alt (DataAlt dc) fields _) =
            all isId fields && any (eqTypes (map idType fields)) (fieldTypes dc)
        valid _ = False
    guard
        ( explicit == nub explicit
            && all valid alts
            && (length defaults == 1 || (null defaults && length explicit == length constructors))
        )

-- | Apply a checked constructor rank to its measured fields.
applyRank ::
    (Integer -> [(Integer, F.Expr)] -> F.Expr) ->
    Integer ->
    [(Int, Integer)] ->
    [Maybe F.Expr] ->
    Maybe F.Expr
applyRank rank constant terms fields =
    rank constant <$> traverse (\(i, n) -> (n,) <$> fields !! i) terms

freshRank :: Check F.Expr
freshRank = do
    position <- gets (length . proofVars)
    let symbol = fixSym ("helper_" ++ show position)
    modify' (\st -> st{proofVars = (symbol, F.intSort) : proofVars st})
    pure (F.EVar symbol)

spendNode :: Check ()
spendNode = do
    remaining <- gets remainingNodes
    guard (remaining > 0)
    modify' (\st -> st{remainingNodes = remaining - 1})

nonnegative :: F.Expr -> F.Expr
nonnegative expr = F.PAtom F.Ge expr (eInt 0)

under :: [F.Expr] -> [F.Expr] -> F.Expr
under facts = F.PImp (F.PAnd facts) . F.PAnd
