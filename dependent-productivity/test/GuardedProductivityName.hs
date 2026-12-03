{-# OPTIONS_GHC -Wno-name-shadowing -Wno-unused-top-binds #-}

module GuardedProductivityName (observe) where

data Stream a = Cell a (Stream a)

-- The optimiser removes this definition. The local name below can survive.
vanishedName :: Stream Bool
vanishedName = error "unreachable source definition"

{-# NOINLINE observe #-}
observe :: Bool
observe = inspect vanishedName 3
  where
    {-# NOINLINE vanishedName #-}
    vanishedName :: Stream Bool
    vanishedName = Cell True vanishedName

{-# NOINLINE inspect #-}
inspect :: Stream Bool -> Int -> Bool
inspect (Cell h rest) n
    | n == 0 = h
    | otherwise = inspect rest (n - 1)
