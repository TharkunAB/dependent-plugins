{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ListTuplePuns #-}

-- | Definitions, promoted functions, and machine-checked inductive proofs
-- registered via 'EqSatLaw' for "Dependent.Plugin.EqSat".
-- Compiled WITHOUT @-fplugin@ so GHC populates full closed type-family
-- ('SourceTable') equations cleanly.
module Defs (
    Nat (..),
    plus (..),
    accPlus (..),
    opaqueOp,
    append (..),
    listLen (..),
    Vec (..),
    vToList,
    TaggedList (..),
    plusZeroR,
    plusSuccR,
    plusAssoc,
    plusComm,
    appendNilR,
    appendAssoc,
    lengthAppend,
    lawPlusZeroR,
    lawPlusSuccR,
    lawPlusAssoc,
    lawPlusComm,
    lawAppendNilR,
    lawAppendAssoc,
    lawLengthAppend,
) where

import Data.Type.Equality ((:~:) (Refl))
import Dependent.EqSat (EqSatLaw (..))

data Nat = Zero | Succ Nat
    deriving (Eq, Ord, Show)

plus :: Nat -> Nat -> Nat
plus Zero n = n
plus (Succ m) n = Succ (plus m n)

accPlus :: Nat -> Nat -> Nat
accPlus m n = go m n
  where
    go Zero acc = acc
    go (Succ k) acc = go k (Succ acc)

-- | Opaque binary operation on 'Nat' (no SourceTable equations exported).
opaqueOp :: Nat -> Nat -> Nat
opaqueOp m n = go m n
  where
    go Zero y = y
    go (Succ x) y = go x (Succ y)

append :: [a] -> [a] -> [a]
append [] ys = ys
append (x : xs) ys = x : append xs ys

listLen :: [a] -> Nat
listLen [] = Zero
listLen (_ : xs) = Succ (listLen xs)

data Vec a (n :: Nat) where
    VNil :: Vec a Zero
    VCons :: a -> Vec a n -> Vec a (Succ n)

vToList :: Vec a n -> [a]
vToList VNil = []
vToList (VCons x xs) = x : vToList xs

newtype TaggedList (xs :: [a]) = MkTaggedList Int
    deriving (Eq, Show)

-- ---------------------------------------------------------------------------
-- Machine-checked Dependent Haskell inductive proofs
-- ---------------------------------------------------------------------------

plusZeroR :: foreach (m :: Nat) -> plus m Zero :~: m
plusZeroR Zero = Refl
plusZeroR (Succ k) = case plusZeroR k of Refl -> Refl

plusSuccR :: foreach (m :: Nat) (n :: Nat) -> plus m (Succ n) :~: Succ (plus m n)
plusSuccR Zero _ = Refl
plusSuccR (Succ k) n = case plusSuccR k n of Refl -> Refl

plusAssoc :: foreach (m :: Nat) (n :: Nat) (k :: Nat) -> plus (plus m n) k :~: plus m (plus n k)
plusAssoc Zero _ _ = Refl
plusAssoc (Succ m') n k = case plusAssoc m' n k of Refl -> Refl

plusComm :: foreach (m :: Nat) (n :: Nat) -> plus m n :~: plus n m
plusComm Zero n = case plusZeroR n of Refl -> Refl
plusComm (Succ m') n =
    case plusComm m' n of
        Refl -> case plusSuccR n m' of Refl -> Refl

appendNilR :: forall a. foreach (xs :: [a]) -> append xs '[] :~: xs
appendNilR [] = Refl
appendNilR (_ : xs') = case appendNilR xs' of Refl -> Refl

appendAssoc ::
    forall a.
    foreach (xs :: [a]) (ys :: [a]) (zs :: [a]) ->
    append (append xs ys) zs :~: append xs (append ys zs)
appendAssoc [] _ _ = Refl
appendAssoc (_ : xs') ys zs = case appendAssoc xs' ys zs of Refl -> Refl

lengthAppend ::
    forall a.
    foreach (xs :: [a]) (ys :: [a]) ->
    listLen (append xs ys) :~: plus (listLen xs) (listLen ys)
lengthAppend [] _ = Refl
lengthAppend (_ : xs') ys = case lengthAppend xs' ys of Refl -> Refl

-- ---------------------------------------------------------------------------
-- Exported EqSatLaw witnesses (typechecked by GHC, lexically scoped via imports)
-- ---------------------------------------------------------------------------

lawPlusZeroR :: EqSatLaw (foreach (m :: Nat) -> plus m Zero :~: m)
lawPlusZeroR = EqSatLaw plusZeroR

lawPlusSuccR :: EqSatLaw (foreach (m :: Nat) (n :: Nat) -> plus m (Succ n) :~: Succ (plus m n))
lawPlusSuccR = EqSatLaw plusSuccR

lawPlusAssoc :: EqSatLaw (foreach (m :: Nat) (n :: Nat) (k :: Nat) -> plus (plus m n) k :~: plus m (plus n k))
lawPlusAssoc = EqSatLaw plusAssoc

lawPlusComm :: EqSatLaw (foreach (m :: Nat) (n :: Nat) -> plus m n :~: plus n m)
lawPlusComm = EqSatLaw plusComm

lawAppendNilR :: forall a. EqSatLaw (foreach (xs :: [a]) -> append xs '[] :~: xs)
lawAppendNilR = EqSatLaw (appendNilR @a)

lawAppendAssoc ::
    forall a.
    EqSatLaw (foreach (xs :: [a]) (ys :: [a]) (zs :: [a]) -> append (append xs ys) zs :~: append xs (append ys zs))
lawAppendAssoc = EqSatLaw (appendAssoc @a)

lawLengthAppend ::
    forall a.
    EqSatLaw (foreach (xs :: [a]) (ys :: [a]) -> listLen (append xs ys) :~: plus (listLen xs) (listLen ys))
lawLengthAppend = EqSatLaw (lengthAppend @a)
