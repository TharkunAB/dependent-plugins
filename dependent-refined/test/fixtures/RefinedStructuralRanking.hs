{-# LANGUAGE DependentTypes #-}

module RefinedStructuralRanking (
    Fuel (..),
    Tree (..),
    shrinkDefault,
    shrinkList,
    shrinkTree,
    leftSlot,
    rightSlot,
    repeatSlotLeft,
    repeatSlotRight,
    partialPayload,
) where

data Fuel = Done | First Fuel | Second Fuel

{-# NOINLINE shrinkDefault #-}
shrinkDefault :: Fuel -> Fuel
shrinkDefault Done = Done
shrinkDefault fuel@(First rest) = case rest of
    First tailFuel -> shrinkDefault (Second tailFuel)
    _ -> fuel
shrinkDefault fuel@(Second rest) = case rest of
    Second tailFuel -> shrinkDefault (First tailFuel)
    _ -> fuel

{-# NOINLINE shrinkList #-}
shrinkList :: [a] -> [a]
shrinkList [] = []
shrinkList xs@(x : tailList) = case tailList of
    [] -> xs
    y : remaining -> case remaining of
        [] -> xs
        _ : rest -> shrinkList (y : x : rest)

data Tree a = Leaf a | Fork (Tree a) (Tree a)

{-# NOINLINE shrinkTree #-}
shrinkTree :: Tree a -> Tree a
shrinkTree tree@Leaf{} = tree
shrinkTree tree@(Fork left right) = case left of
    Leaf{} -> tree
    Fork branch _ -> shrinkTree (Fork right branch)

{-# NOINLINE leftSlot #-}
leftSlot :: Fuel -> Bool -> Bool
leftSlot (First fuel) flag = case fuel of
    First rest -> rightSlot flag (Second rest)
    _ -> flag
leftSlot _ flag = flag

{-# NOINLINE rightSlot #-}
rightSlot :: Bool -> Fuel -> Bool
rightSlot flag (Second fuel) = case fuel of
    Second rest -> leftSlot (First rest) flag
    _ -> flag
rightSlot flag _ = flag

{-# NOINLINE repeatSlotLeft #-}
repeatSlotLeft :: Fuel -> Bool -> Bool
repeatSlotLeft (First rest) flag = repeatSlotRight flag (Second rest)
repeatSlotLeft _ flag = flag

{-# NOINLINE repeatSlotRight #-}
repeatSlotRight :: Bool -> Fuel -> Bool
repeatSlotRight flag (Second rest) = repeatSlotLeft (First rest) flag
repeatSlotRight flag _ = flag

{-# NOINLINE partialPayload #-}
partialPayload :: [a] -> [a]
partialPayload [] = []
partialPayload xs@(_ : tailList) = case tailList of
    [] -> xs
    _ : rest -> partialPayload (error "partial payload" : rest)
