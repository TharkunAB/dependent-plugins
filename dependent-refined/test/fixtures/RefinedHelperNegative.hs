{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -Wno-inline-rule-shadowing #-}

module RefinedHelperNegative (
    N (..),
    usesIdentity,
    needsStrict,
    usesPartial,
    usesAssumed,
    usesRewritten,
) where

data N = Z | S N

{-# TOTAL badHalf #-}
{-# NOINLINE badHalf #-}
badHalf :: N -> N
badHalf Z = Z
badHalf (S n) = S n

-- The outer constructor match is already a strict descent.
{-# TOTAL usesIdentity #-}
usesIdentity :: N -> N
usesIdentity Z = Z
usesIdentity (S n) = S (usesIdentity (badHalf n))

-- This call repeats the same input with the actual helper.
needsStrict :: N -> N
needsStrict Z = Z
needsStrict x@(S _) = S (needsStrict (badHalf x))

{-# NOINLINE partialHalf #-}
partialHalf :: N -> N
partialHalf Z = error "partial helper"
partialHalf (S n) = n

usesPartial :: N -> N
usesPartial Z = Z
usesPartial (S n) = S (usesPartial (partialHalf n))

{-# TERMINATING assumingHalf #-}
{-# NOINLINE assumingHalf #-}
assumingHalf :: N -> N
assumingHalf n = assumingHalf n

usesAssumed :: N -> N
usesAssumed Z = Z
usesAssumed (S n) = S (usesAssumed (assumingHalf n))

{-# NOINLINE rewrittenHalf #-}
rewrittenHalf :: N -> N
rewrittenHalf Z = Z
rewrittenHalf (S Z) = Z
rewrittenHalf (S (S n)) = S (rewrittenHalf n)

{-# RULES "reverse helper descent" forall n. rewrittenHalf n = n #-}

usesRewritten :: N -> N
usesRewritten Z = Z
usesRewritten x@(S _) = S (usesRewritten (rewrittenHalf x))
