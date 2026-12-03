{-# LANGUAGE LambdaCase #-}

-- | Checked ranking certificates for first-order Core SCCs.
module Dependent.Plugin.Refined.Ranking (proveRankingScc) where

import Control.Monad (guard)
import Control.Monad.State.Strict (StateT, execStateT, gets, lift, modify')
import Data.List (find, nub, sort)
import Data.Maybe (catMaybes)
import GHC.Builtin.Modules (gHC_INTERNAL_NUM_INTEGER)
import GHC.Core.Multiplicity (scaledThing)
import GHC.Core.TyCo.Compare (eqType, eqTypes)
import GHC.Plugins

import Dependent.Plugin.Refined.Smt (
    MeasureClause (..),
    MeasureSpec (..),
    RefinedPluginOpts (..),
    SmtResult (..),
    checkValidityFixpoint,
    eInt,
    fixSym,
 )
import Language.Fixpoint.Types qualified as F

-- | An instantiated datatype and its checked constructor field projections.
data Measure = Measure !Type ![(DataCon, [Type], Integer, [(Int, Integer)])]

-- | The supported interpretations of a Core value in a ranking query.
data Value
    = IntegerValue
    | BoolValue
    | MeasuredValue !Measure

-- | An SCC member with its value parameters separated from its body.
data Member = Member !Id ![Id] !CoreExpr

-- | A recursive call with its path conditions and both sets of ranks.
data Step = Step ![F.Expr] ![Maybe F.Expr] ![Maybe F.Expr]

-- | The traversal budget and the data collected for the solver.
data Walk = Walk
    { walkBudget :: !Int
    , walkSymbols :: ![(F.Symbol, F.Sort)]
    , walkSteps :: ![Step]
    }

-- | A traversal that fails for unsupported Core or when its budget runs out.
type Ranking = StateT Walk Maybe

{- Note [Ranking over finite arguments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC's totality verdict quantifies over finite total arguments. A measure
assigns an integer to each constructor tree by recursion on its direct
fields. Validate every constructor clause. Its expression must be
nonnegative for all nonnegative ranks of the recursive fields.

Each symbolic variable stands for a value in the supported fragment.
Only an inspected constructor match can relate its rank to field ranks.
The checker visits every alternative, even when it cannot derive a guard.
It also visits constructor fields, let bindings, and arguments of calls.
These checks cover work that laziness can defer.

A candidate gives each member a fixed tuple of ranks. Check strict
lexicographic descent and lower bounds on both endpoints of every call.
A solver failure rejects a candidate. It does not prove divergence.
-}

-- | Prove a ranking function for all calls in a supported first-order SCC.
proveRankingScc :: RefinedPluginOpts -> IO Bool -> [TotalityBinding] -> IO Bool
proveRankingScc opts rulesSafe bindings = case prepare of
    Nothing -> pure False
    Just (measures, work, candidates) -> do
        safe <- rulesSafe
        valid <- if safe then allM nonnegative measures else pure False
        if valid
            then anyM (prove (walkSymbols work) . obligations (walkSteps work)) candidates
            else pure False
  where
    prepare = do
        guard (not (null bindings) && all tbUserBinding bindings)
        members <- traverse memberOf bindings
        let paramTypes = concatMap (\(Member _ params _) -> map idType params) members
            -- Module options can mention a datatype absent from this SCC.
            findDomain name ty = case splitTyConApp_maybe (coreFullView ty) of
                Just (tc, _) -> name == getOccString tc || name == qualifiedName tc
                _ -> False
            domains name = nubTypes (filter (findDomain name) paramTypes)
        measures <-
            fmap catMaybes $
                traverse
                    ( \spec@(MeasureSpec name _) -> case domains name of
                        [] -> Just Nothing
                        [domain] -> Just <$> resolveMeasure spec domain
                        _ -> Nothing
                    )
                    (optMeasures opts)
        guard (uniqueTypes [ty | Measure ty _ <- measures])
        work <- execStateT (mapM_ (walkMember (valueOf measures) members) members) (Walk 512 [] [])
        guard (not (null (walkSteps work)))
        let bound = minimum [length params | Member _ params _ <- members]
            slots = [i | i <- [0 .. bound - 1], all (hasRankAt i measures) members]
            candidates = [[i] | i <- slots] ++ [[i, j] | i <- slots, j <- slots, i /= j]
        guard (not (null candidates))
        pure (measures, work, take 32 candidates)

    memberOf binding = do
        let (params, body) = collectBinders (tbExpr binding)
        guard (not (null params) && all isId params)
        pure (Member (tbId binding) params body)

    hasRankAt i measures (Member _ params _) = case valueOf measures (idType (params !! i)) of
        Just IntegerValue -> True
        Just MeasuredValue{} -> True
        _ -> False

    prove vars goal = do
        result <- checkValidityFixpoint opts vars [] [] [] goal
        pure (result == SmtValid)

    nonnegative (Measure _ clauses) = allM clauseNonnegative clauses
    clauseNonnegative (_, _, constant, terms) =
        let symbols = [(fixSym ("field_" ++ show i), F.intSort) | (i, _) <- terms]
            fields = map (F.EVar . fst) symbols
            result = addTerms constant (zip (map snd terms) fields)
         in prove symbols (F.PImp (F.PAnd (map nonNeg fields)) (nonNeg result))

-- | Remove repeats using Core type equality.
nubTypes :: [Type] -> [Type]
nubTypes = foldr (\ty xs -> if any (eqType ty) xs then xs else ty : xs) []

-- | Check that every measure has a different domain.
uniqueTypes :: [Type] -> Bool
uniqueTypes types = length types == length (nubTypes types)

-- | Obtain the module-qualified name accepted by the option parser.
qualifiedName :: (NamedThing a) => a -> String
qualifiedName a = case nameModule_maybe (getName a) of
    Just m -> moduleNameString (moduleName m) ++ "." ++ getOccString a
    Nothing -> getOccString a

-- | Check constructor coverage, representation and field identities.
resolveMeasure :: MeasureSpec -> Type -> Maybe Measure
resolveMeasure (MeasureSpec _ clauses) domain = do
    (tc, args) <- splitTyConApp_maybe (coreFullView domain)
    let constructors = tyConDataCons tc
        names = map getOccString constructors
        declared = [name | MeasureClause name _ _ <- clauses]
    guard (isVanillaAlgTyCon tc && isLiftedTypeKind (typeKind domain) && not (isNewTyCon tc) && not (null constructors))
    guard (sort names == sort declared)
    Measure domain <$> traverse (resolveClause args) constructors
  where
    resolveClause args dc = do
        guard (isVanillaDataCon dc)
        fields <- map scaledThing <$> dataConInstOrigArgTys_maybe dc args
        representation <- map scaledThing <$> dataConInstArgTys_maybe dc args
        let supported ty = any (eqType ty) [domain, integerTy, boolTy]
        guard (eqTypes fields representation && all supported fields)
        MeasureClause _ constant terms <- find (\(MeasureClause name _ _) -> name == getOccString dc) clauses
        let positions = map fst terms
        guard (positions == nub positions && all (\i -> i >= 0 && i < length fields && eqType (fields !! i) domain) positions)
        pure (dc, fields, constant, terms)

-- | Select the solver interpretation from the exact type of a value.
valueOf :: [Measure] -> Type -> Maybe Value
valueOf measures ty
    | eqType ty integerTy = Just IntegerValue
    | eqType ty boolTy = Just BoolValue
    | otherwise = MeasuredValue <$> find (\(Measure domain _) -> eqType domain ty) measures

-- | Introduce a fresh variable of the requested solver sort.
newSymbol :: F.Sort -> Ranking F.Expr
newSymbol sort' = do
    position <- gets (length . walkSymbols)
    let symbol = fixSym ("rank_" ++ show position)
    modify' (\st -> st{walkSymbols = (symbol, sort') : walkSymbols st})
    pure (F.EVar symbol)

-- | Bind an input value and record a lower bound for a measured input.
bindValue :: (Type -> Maybe Value) -> Id -> Ranking (Maybe F.Expr, [F.Expr])
bindValue valueOfType v = case valueOfType (idType v) of
    Just IntegerValue -> (,[]) . Just <$> newSymbol F.intSort
    Just BoolValue -> (,[]) . Just <$> newSymbol F.boolSort
    Just MeasuredValue{} -> do
        rank <- newSymbol F.intSort
        pure (Just rank, [nonNeg rank])
    Nothing -> lift Nothing

-- | Give local values a symbol so repeated uses do not duplicate large terms.
nameValue :: (Type -> Maybe Value) -> Id -> Maybe F.Expr -> Ranking (Maybe F.Expr, [F.Expr])
nameValue _ _ Nothing = pure (Nothing, [])
nameValue valueOfType v (Just value) = do
    kind <- lift (valueOfType (idType v))
    let (sort', equal) = case kind of
            BoolValue -> (F.boolSort, \a b -> F.PAnd [F.PImp a b, F.PImp b a])
            _ -> (F.intSort, F.PAtom F.Eq)
    symbol <- newSymbol sort'
    pure (Just symbol, [equal symbol value])

-- | Check the body and collect every call to an SCC member.
walkMember :: (Type -> Maybe Value) -> [Member] -> Member -> Ranking ()
walkMember valueOfType members (Member _ params body) = do
    (ranks, assumptions) <- unzip <$> traverse (bindValue valueOfType) params
    let walkExpr scope guards expr = do
            remaining <- gets walkBudget
            guard (remaining > 0)
            modify' (\st -> st{walkBudget = remaining - 1})
            walkExpr' scope guards expr

        walkExpr' scope guards expr
            | Tick _ inner <- expr = walkExpr scope guards inner
            | Let (NonRec v bound) inner <- expr
            , isId v = do
                (val, facts) <- walkExpr scope guards bound >>= nameValue valueOfType v
                walkExpr (extendVarEnv scope v val) (facts ++ guards) inner
            | Case scrut binder _ alts <- expr
            , isId binder = do
                (value, facts) <- walkExpr scope guards scrut >>= nameValue valueOfType binder
                kind <- lift (valueOfType (exprType scrut))
                lift (checkAlternatives kind alts)
                let scope' = extendVarEnv scope binder value
                    -- A Boolean DEFAULT excludes the one explicit constructor.
                    withBoolDefault alt = case (kind, alts, alt) of
                        (BoolValue, [Alt DEFAULT [] _, Alt (DataAlt dc) [] _], Alt DEFAULT [] rhs) ->
                            Alt (DataAlt (if dc == trueDataCon then falseDataCon else trueDataCon)) [] rhs
                        _ -> alt
                mapM_ (walkAlt scope' (facts ++ guards) value kind . withBoolDefault) alts
                pure Nothing
            | (Var fun, args) <- collectArgs expr =
                case args of
                    [] | Just val <- lookupVarEnv scope fun -> pure val
                    _ -> walkCall scope guards expr fun args
            | otherwise = lift Nothing

        walkCall scope guards expr fun args
            | Just (Member _ target _) <- find (\(Member v _ _) -> fun == v) members = do
                guard (all (not . isTyCoArg) args && eqTypes (map exprType args) (map idType target))
                next <- traverse (walkExpr scope guards) args
                modify' (\st -> st{walkSteps = Step guards ranks next : walkSteps st})
                pure Nothing
            | isDataConWorkId_maybe fun == Just integerISDataCon
            , [Lit (LitNumber LitNumInt n)] <- args =
                pure (Just (eInt n))
            | Just op <- integerOp fun
            , [a, b] <- args
            , all (eqType integerTy . exprType) [a, b] = do
                left <- walkExpr scope guards a
                right <- walkExpr scope guards b
                pure (op <$> left <*> right)
            | Just dc <- isDataConId_maybe fun
            , all isTyCoArg args
            , zeroPayloadProofDataCon_maybe (exprType expr) == Just dc =
                pure Nothing
            | Just dc <- isDataConWorkId_maybe fun = do
                let values = filter isValArg args
                case valueOfType (exprType expr) of
                    Just BoolValue | null values, dc == trueDataCon -> pure (Just F.PTrue)
                    Just BoolValue | null values, dc == falseDataCon -> pure (Just (F.PNot F.PTrue))
                    Just (MeasuredValue (Measure _ clauses))
                        | Just (_, fields, constant, terms) <- find (\(con, _, _, _) -> con == dc) clauses -> do
                            guard (eqTypes (map exprType values) fields)
                            outputs <- traverse (walkExpr scope guards) values
                            pure (addTerms constant <$> traverse (\(i, n) -> (n,) <$> outputs !! i) terms)
                    _ | null values, dataConRepArity dc == 0 -> pure Nothing
                    _ -> lift Nothing
            | otherwise = lift Nothing

        walkAlt scope guards value kind (Alt alt fields rhs) = case (kind, alt) of
            (_, DEFAULT) -> walkExpr scope guards rhs
            (BoolValue, DataAlt dc) ->
                let test e = if dc == trueDataCon then e else F.PNot e
                 in walkExpr scope (maybe guards (\val -> test val : guards) value) rhs
            (MeasuredValue (Measure _ clauses), DataAlt dc) -> do
                (_, _, constant, terms) <- lift (find (\(con, _, _, _) -> con == dc) clauses)
                (vals, facts) <- unzip <$> traverse (bindValue valueOfType) fields
                let scope' = extendVarEnvList scope (zip fields vals)
                    equation = do
                        rank <- value
                        operands <- traverse (\(i, n) -> (n,) <$> vals !! i) terms
                        pure (F.PAtom F.Eq rank (addTerms constant operands))
                walkExpr scope' (catMaybes [equation] ++ concat facts ++ guards) rhs
            _ -> lift Nothing

    _ <- walkExpr (mkVarEnv (zip params ranks)) (concat assumptions) body
    pure ()

-- | Check coverage and exact worker argument types of the alternatives.
checkAlternatives :: Value -> [CoreAlt] -> Maybe ()
checkAlternatives kind alts = do
    let cases = case kind of
            BoolValue -> [(falseDataCon, []), (trueDataCon, [])]
            MeasuredValue (Measure _ clauses) -> [(dc, fields) | (dc, fields, _, _) <- clauses]
            IntegerValue -> []
        heads = [dc | Alt (DataAlt dc) _ _ <- alts]
        defaultCount = length [() | Alt DEFAULT [] _ <- alts]
        wellTyped (Alt DEFAULT fields _) = null fields
        wellTyped (Alt (DataAlt dc) fields _) =
            all isId fields && maybe False (eqTypes (map idType fields)) (lookup dc cases)
        wellTyped _ = False
    guard
        ( not (null cases)
            && heads == nub heads
            && all wellTyped alts
            && (defaultCount == 1 || (defaultCount == 0 && length heads == length cases))
        )

-- | Recognize the supported unbounded Integer primitives by name and module.
integerOp :: Id -> Maybe (F.Expr -> F.Expr -> F.Expr)
integerOp v
    | isGlobalId v
    , nameModule_maybe (idName v) == Just gHC_INTERNAL_NUM_INTEGER =
        lookup
            (getOccString v)
            [ ("integerAdd", F.EBin F.Plus)
            , ("integerSub", F.EBin F.Minus)
            , ("integerMul", F.EBin F.Times)
            , ("integerLt", F.PAtom F.Lt)
            , ("integerLe", F.PAtom F.Le)
            , ("integerGt", F.PAtom F.Gt)
            , ("integerGe", F.PAtom F.Ge)
            , ("integerEq", F.PAtom F.Eq)
            , ("integerNe", F.PAtom F.Ne)
            ]
    | otherwise = Nothing

-- | Apply a constructor's constant and field coefficients.
addTerms :: Integer -> [(Integer, F.Expr)] -> F.Expr
addTerms constant = foldl' (F.EBin F.Plus) (eInt constant) . map (\(n, e) -> F.EBin F.Times (eInt n) e)

-- | Express the lower bound on a rank.
nonNeg :: F.Expr -> F.Expr
nonNeg e = F.PAtom F.Ge e (eInt 0)

-- | Require lower bounds and strict descent on every recursive call.
obligations :: [Step] -> [Int] -> F.Expr
obligations steps slots = F.PAnd (map onStep steps)
  where
    onStep (Step guards old new) =
        case traverse (\i -> (,) <$> old !! i <*> new !! i) slots of
            Nothing -> F.PNot F.PTrue
            Just ranks ->
                F.PImp
                    (F.PAnd guards)
                    (F.PAnd (map nonNeg (map fst ranks ++ map snd ranks) ++ [less ranks]))
    less [] = F.PNot F.PTrue
    less [(old, new)] = F.PAtom F.Lt new old
    less ((old, new) : rest) =
        F.POr [F.PAtom F.Lt new old, F.PAnd [F.PAtom F.Eq new old, less rest]]

-- | Stop at the first failed constructor check.
allM :: (Monad m) => (a -> m Bool) -> [a] -> m Bool
allM _ [] = pure True
allM f (x : xs) = f x >>= \ok -> if ok then allM f xs else pure False

-- | Stop at the first proved ranking candidate.
anyM :: (Monad m) => (a -> m Bool) -> [a] -> m Bool
anyM _ [] = pure False
anyM f (x : xs) = f x >>= \ok -> if ok then pure True else anyM f xs
