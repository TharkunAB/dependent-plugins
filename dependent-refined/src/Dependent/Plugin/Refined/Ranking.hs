{-# LANGUAGE LambdaCase #-}

-- | Checked ranking certificates for first-order Core SCCs.
module Dependent.Plugin.Refined.Ranking (proveRankingScc) where

import Control.Monad (forM, guard)
import Control.Monad.State.Strict (StateT, execStateT, gets, lift, modify')
import Data.List (find, intersect, nub, sort)
import Data.Maybe (catMaybes)
import GHC.Builtin.Modules (gHC_INTERNAL_NUM_INTEGER)
import GHC.Core.Multiplicity (scaledThing)
import GHC.Core.TyCo.Compare (eqType, eqTypes)
import GHC.Platform (Platform)
import GHC.Plugins

import Dependent.Plugin.Refined.HelperBounds (ConstructorRank, HelperBound, helperFacts, proveHelperBound)
import Dependent.Plugin.Refined.NumericRank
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
data Measure = Measure !Type ![ConstructorRank]

-- | The supported interpretations of a Core value in a ranking query.
data Value
    = IntegerValue
    | NumericValue !NumberDomain
    | BoolValue
    | MeasuredValue !Measure
    | OpaqueValue

-- | An SCC member with separate type and value parameters.
data Member = Member !Id ![TyVar] ![Id] !CoreExpr

-- | A recursive call with its path conditions and source and target ranks.
data Step = Step ![F.Expr] !Id ![Maybe F.Expr] !Id ![Maybe F.Expr]

-- | The traversal budget and the data collected for the solver.
data Walk = Walk
    { walkBudget :: !Int
    , walkSymbols :: ![(F.Symbol, F.Sort)]
    , walkSteps :: ![Step]
    , walkHelperFacts :: ![F.Expr]
    , walkSafety :: ![F.Expr]
    }

-- | A traversal that fails for unsupported Core or when its budget runs out.
type Ranking = StateT Walk Maybe

{- Note [Ranking over finite arguments]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC's totality verdict quantifies over finite total arguments. A measure
assigns an integer to each constructor tree by recursion on its direct
fields. Validate every constructor clause. Its expression must be
nonnegative for all nonnegative ranks of the recursive fields.
The default measure counts a non-nullary constructor and its direct
recursive fields. It assigns zero to a nullary constructor. A recursive
field has exactly the instantiated type of the result. Unmeasured
lifted payloads can pass through the body without contributing a rank.

Each symbolic variable stands for a value in the supported fragment.
Only an inspected constructor match can relate its rank to field ranks.
The checker visits every alternative, even when it cannot derive a guard.
It also visits constructor fields, let bindings, and arguments of calls.
These checks cover work that laziness can defer.

A candidate gives each member a fixed tuple of parameter slots. The
tuples have the same length and can use different slots. Check strict
lexicographic descent and lower bounds on both endpoints of every call,
using the source member's slots at entry and the target member's slots
at the call. A polymorphic call must preserve the type parameters.
A solver failure rejects a candidate. It does not prove divergence.
-}

-- | Prove a ranking function for all calls in a supported first-order SCC.
proveRankingScc :: RefinedPluginOpts -> Platform -> IO Bool -> (Id -> IO (Maybe CoreExpr)) -> [TotalityBinding] -> IO Bool
proveRankingScc opts platform rulesSafe lookupHelper bindings = case prepare of
    Nothing -> pure False
    Just (measures, members, candidates) -> do
        safe <- rulesSafe
        valid <- if safe then allM nonnegative measures else pure False
        if valid
            then do
                helpers <- verifiedHelpers measures members
                case execStateT (mapM_ (walkMember platform (valueOf measures) helpers members) members) (Walk 512 [] [] [] []) of
                    Just work | not (null (walkSteps work)) -> do
                        let validGoal = prove (walkSymbols work) . F.PImp (F.PAnd (walkHelperFacts work))
                        defined <- case walkSafety work of
                            [] -> pure True
                            conditions -> validGoal (F.PAnd conditions)
                        if defined then anyM (validGoal . obligations (walkSteps work)) candidates else pure False
                    _ -> pure False
            else pure False
  where
    prepare = do
        guard (not (null bindings) && all tbUserBinding bindings)
        members <- traverse memberOf bindings
        let paramTypes = nubTypes (concatMap (\(Member _ _ params _) -> map idType params) members)
            tyCons = nub [tc | ty <- paramTypes, Just (tc, _) <- [splitTyConApp_maybe (coreFullView ty)]]
            specs = optMeasures opts
        guard (all (\spec -> length (filter (matchesMeasure spec) tyCons) <= 1) specs)
        measures <- catMaybes <$> traverse (measureFor specs) paramTypes
        let slots = [(fn, [i | (i, v) <- zip [0 ..] params, hasRank measures v]) | Member fn _ params _ <- members]
            candidates = rankCandidates slots
        guard (not (null candidates))
        pure (measures, members, take 32 candidates)

    verifiedHelpers measures members = do
        let membersSet = mkVarSet [fn | Member fn _ _ _ <- members]
            eligible v = isId v && not (v `elemVarSet` membersSet)
            freeIds = nub [v | Member _ _ _ body <- members, v <- exprSomeFreeVarsList eligible body]
            measured v = do
                (_, _, _, input, output) <- splitFunTy_maybe (idType v)
                guard (eqType input output)
                case valueOf measures input of
                    Just (MeasuredValue measure) -> Just measure
                    _ -> Nothing
            candidates = take 16 [(v, measure) | v <- freeIds, Just measure <- [measured v]]
        proven <- forM candidates $ \(v, Measure domain clauses) -> do
            body <- lookupHelper v
            bound <- case body of
                Just rhs -> proveHelperBound opts domain clauses addTerms v rhs
                Nothing -> pure Nothing
            pure ((v,) <$> bound)
        pure (mkVarEnv (catMaybes proven))

    memberOf binding = do
        let (params, body) = collectBinders (tbExpr binding)
            (typeParams, valueParams) = span isTyVar params
        guard (not (null valueParams) && all isId valueParams)
        pure (Member (tbId binding) typeParams valueParams body)

    hasRank measures v = case valueOf measures (idType v) of
        Nothing -> False
        Just BoolValue -> False
        Just OpaqueValue -> False
        Just _ -> True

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

-- | Try the same slots first, then vary the slots of individual members.
rankCandidates :: [(Id, [Int])] -> [IdEnv [Int]]
rankCandidates [] = []
rankCandidates members@((_, first) : rest) =
    [mkVarEnv [(fn, slots) | (fn, _) <- members] | slots <- singles common ++ pairs common]
        ++ distinct singles
        ++ distinct pairs
  where
    common = foldl' intersect first (map snd rest)
    singles slots = [[i] | i <- slots]
    pairs slots = [[i, j] | i <- slots, j <- slots, i /= j]
    distinct choose =
        [ mkVarEnv choices
        | choices@((_, firstSlots) : otherSlots) <- traverse (\(fn, slots) -> map (fn,) (choose slots)) members
        , any ((/= firstSlots) . snd) otherSlots
        ]

-- | Obtain the module-qualified name accepted by the option parser.
qualifiedName :: (NamedThing a) => a -> String
qualifiedName a = case nameModule_maybe (getName a) of
    Just m -> moduleNameString (moduleName m) ++ "." ++ getOccString a
    Nothing -> getOccString a

-- | Resolve options on the datatype and instantiate its measure at this type.
measureFor :: [MeasureSpec] -> Type -> Maybe (Maybe Measure)
measureFor specs domain = case splitTyConApp_maybe (coreFullView domain) of
    Just (tc, _) -> case filter (\spec -> matchesMeasure spec tc) specs of
        [] -> Just (if numericOrBool then Nothing else resolveMeasure Nothing domain)
        [spec] -> Just <$> resolveMeasure (Just spec) domain
        _ -> Nothing
    Nothing -> Just Nothing
  where
    numericOrBool = any (eqType domain) [integerTy, naturalTy, intTy, boolTy]

-- | Match a constructor type name without choosing between distinct datatypes.
matchesMeasure :: MeasureSpec -> TyCon -> Bool
matchesMeasure (MeasureSpec name _) tc = name == getOccString tc || name == qualifiedName tc

-- | Check constructor coverage, representation and field identities.
resolveMeasure :: Maybe MeasureSpec -> Type -> Maybe Measure
resolveMeasure spec domain = do
    (tc, args) <- splitTyConApp_maybe (coreFullView domain)
    let constructors = tyConDataCons tc
    guard (isVanillaAlgTyCon tc && isLiftedTypeKind (typeKind domain) && not (isNewTyCon tc) && not (null constructors))
    case spec of
        Just (MeasureSpec _ clauses) ->
            guard (sort (map getOccString constructors) == sort [name | MeasureClause name _ _ <- clauses])
        Nothing -> pure ()
    clauses <- traverse (resolveClause args) constructors
    case spec of
        Just _ -> pure ()
        Nothing -> guard (any (\(_, _, _, terms) -> not (null terms)) clauses)
    pure (Measure domain clauses)
  where
    resolveClause args dc = do
        guard (isVanillaDataCon dc)
        fields <- map scaledThing <$> dataConInstOrigArgTys_maybe dc args
        representation <- map scaledThing <$> dataConInstArgTys_maybe dc args
        guard (eqTypes fields representation && all (isLiftedTypeKind . typeKind) fields)
        let recursive = [i | (i, ty) <- zip [0 ..] fields, eqType ty domain]
        (constant, terms) <- case spec of
            Nothing -> pure (if null fields then 0 else 1, [(i, 1) | i <- recursive])
            Just (MeasureSpec _ clauses) -> do
                MeasureClause _ constant terms <- find (\(MeasureClause name _ _) -> name == getOccString dc) clauses
                let positions = map fst terms
                guard (positions == nub positions && all (\i -> elem i recursive) positions)
                pure (constant, terms)
        pure (dc, fields, constant, terms)

-- | Select the solver interpretation from the exact type of a value.
valueOf :: [Measure] -> Type -> Maybe Value
valueOf measures ty
    | eqType ty integerTy = Just IntegerValue
    | Just d <- numberDomain ty = Just (NumericValue d)
    | eqType ty boolTy = Just BoolValue
    | Just measure <- find (\(Measure domain _) -> eqType domain ty) measures = Just (MeasuredValue measure)
    | isLiftedTypeKind (typeKind ty) = Just OpaqueValue
    | otherwise = Nothing

-- | Introduce a fresh variable of the requested solver sort.
newSymbol :: F.Sort -> Ranking F.Expr
newSymbol sort' = do
    position <- gets (length . walkSymbols)
    let symbol = fixSym ("rank_" ++ show position)
    modify' (\st -> st{walkSymbols = (symbol, sort') : walkSymbols st})
    pure (F.EVar symbol)

-- | Bind an input value and record a lower bound for a measured input.
bindValue :: Platform -> (Type -> Maybe Value) -> Id -> Ranking (Maybe F.Expr, [F.Expr])
bindValue platform valueOfType v = case valueOfType (idType v) of
    Just (NumericValue d) -> do
        x <- newSymbol F.intSort
        pure (Just x, numberBounds platform d x)
    Just IntegerValue -> (,[]) . Just <$> newSymbol F.intSort
    Just BoolValue -> (,[]) . Just <$> newSymbol F.boolSort
    Just MeasuredValue{} -> do
        rank <- newSymbol F.intSort
        pure (Just rank, [nonNeg rank])
    Just OpaqueValue -> pure (Nothing, [])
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
walkMember :: Platform -> (Type -> Maybe Value) -> IdEnv HelperBound -> [Member] -> Member -> Ranking ()
walkMember platform valueOfType helpers members (Member source typeParams params body) = do
    (ranks, assumptions) <- unzip <$> traverse (bindValue platform valueOfType) params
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
            | Just (Member target targetTypes targetParams _) <- find (\(Member v _ _ _) -> fun == v) members = do
                let (typeArgs, valueArgs) = splitAt (length targetTypes) args
                instantiated <- lift (traverse (\case Type ty -> Just ty; _ -> Nothing) typeArgs)
                guard (eqTypes instantiated (map mkTyVarTy typeParams))
                let expected = map (substTyWith targetTypes instantiated . idType) targetParams
                guard (all (not . isTyCoArg) valueArgs && eqTypes (map exprType valueArgs) expected)
                next <- traverse (walkExpr scope guards) valueArgs
                modify' (\st -> st{walkSteps = Step guards source ranks target next : walkSteps st})
                pure Nothing
            | Just n <- numberLiteral platform fun args = pure (Just (eInt n))
            | Just (op, a, b) <- numberCall fun args = do
                left <- walkExpr scope guards a
                right <- walkExpr scope guards b
                (result, conditions) <- lift (applyNumberOp platform op left right)
                let requirements = map (F.PImp (F.PAnd guards)) conditions
                modify' (\st -> st{walkSafety = requirements ++ walkSafety st})
                pure result
            | isDataConWorkId_maybe fun == Just integerISDataCon
            , [Lit (LitNumber LitNumInt n)] <- args =
                pure (Just (eInt n))
            | Just op <- integerOp fun
            , [a, b] <- args
            , all (eqType integerTy . exprType) [a, b] = do
                left <- walkExpr scope guards a
                right <- walkExpr scope guards b
                pure (op <$> left <*> right)
            | Just bound <- lookupVarEnv helpers fun
            , [arg] <- args
            , not (isTyCoArg arg) = do
                input <- walkExpr scope guards arg >>= lift
                output <- newSymbol F.intSort
                let facts = F.PImp (F.PAnd (nonNeg input : guards)) (F.PAnd (helperFacts bound input output))
                modify' (\st -> st{walkHelperFacts = facts : walkHelperFacts st})
                pure (Just output)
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
                (vals, facts) <- unzip <$> traverse (bindValue platform valueOfType) fields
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
            _ -> []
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
obligations :: [Step] -> IdEnv [Int] -> F.Expr
obligations steps candidate = F.PAnd (map onStep steps)
  where
    onStep (Step guards source old target new) =
        case zip <$> ranksAt source old <*> ranksAt target new of
            Nothing -> F.PNot F.PTrue
            Just ranks ->
                F.PImp
                    (F.PAnd guards)
                    (F.PAnd (map nonNeg (map fst ranks ++ map snd ranks) ++ [less ranks]))
    ranksAt member ranks = lookupVarEnv candidate member >>= traverse (ranks !!)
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
