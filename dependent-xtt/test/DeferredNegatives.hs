{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE Modifiers #-}
{-# OPTIONS_GHC -fdefer-type-errors -Wno-deferred-type-errors #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.XTT -fplugin-opt=Dependent.Plugin.XTT:strict-total #-}

{- | Negative control tests compiled with @-fdefer-type-errors@ so the runner
verifies that invalid paths, mismatched boundaries, wrong 'CoeI' targets,
non-constant 'coePath', mismatched-endpoint UIP, missing Givens, and unchecked
functions under @strict-total@ are all rejected at typecheck time.
-}
module DeferredNegatives (
    badBoolPath,
    badNotPathId,
    badPathAtWrongEnd,
    badCoeITarget,
    badXttCoeEndpoints,
    badPathUipDiffEndpoints,
    badTransportWithoutGiven,
    badStrictTotalUnchecked,
) where

import Data.Type.Equality ((:~:) (Refl), (:~~:) (HRefl))
import GHC.Matchability (U)
import Prelude (Bool (..), Int)

import Defs (Prop)
import Dependent.XTT (
    CoeI,
    ConstL,
    EndpointsL,
    I (..),
    Path (..),
    PathAt,
    coePath,
    funExtPath,
    id (..),
    not (..),
    substPath,
    withPath,
    (.) (..),
 )
import UncheckedDefs (uncheckedNot (..))

-- | False ground path: @Path Bool 'True 'False@ is uninhabited.
badBoolPath :: Path Bool 'True 'False
badBoolPath = ReflPath

-- | False function path: @not@ is not pointwise equal to @id@.
badNotPathId :: Path (Bool %U -> Bool) not id
badNotPathId = funExtPath go
  where
    go :: foreach (b :: Bool) -> Path Bool (not b) (id b)
    go True = ReflPath
    go False = ReflPath

-- | Mismatched boundary: @PathAt Bool 'True 'True 'ReflPath 'I0@ is @'True@, not @'False@.
badPathAtWrongEnd :: PathAt Bool 'True 'True 'ReflPath 'I0 :~: 'False
badPathAtWrongEnd = Refl

-- | Wrong 'CoeI' target: @CoeI (ConstL Bool) 'I0 'I1 'True@ reduces to @'True@, not @'False@.
badCoeITarget :: CoeI (ConstL Bool) 'I0 'I1 'True :~: 'False
badCoeITarget = Refl

-- | Non-constant line coercion @EndpointsL Bool Int@ from @'I0@ to @'I1@ must be rejected.
badXttCoeEndpoints :: Bool -> Int
badXttCoeEndpoints = coePath @(EndpointsL Bool Int) @'I0 @'I1

-- | Boundary-sensitive exactness must reject equating paths with different endpoints.
badPathUipDiffEndpoints ::
    ('ReflPath :: Path Bool 'True 'True)
        :~~: ('ReflPath :: Path Bool 'False 'False)
badPathUipDiffEndpoints = HRefl

-- | Transport without an in-scope 'PathGiven' witness must be rejected.
badTransportWithoutGiven :: Prop (not . not) -> Prop id
badTransportWithoutGiven = substPath @(Bool %U -> Bool) @Prop @(not . not) @id

-- | Under @strict-total@, transport across an unchecked function must be rejected.
badStrictTotalUnchecked :: Prop (uncheckedNot . uncheckedNot) -> Prop id
badStrictTotalUnchecked px =
    withPath pf (substPath @(Bool %U -> Bool) @Prop @(uncheckedNot . uncheckedNot) @id px)
  where
    pf :: Path (Bool %U -> Bool) (uncheckedNot . uncheckedNot) id
    pf = funExtPath go

    go :: foreach (b :: Bool) -> Path Bool ((uncheckedNot . uncheckedNot) b) (id b)
    go True = ReflPath
    go False = ReflPath
