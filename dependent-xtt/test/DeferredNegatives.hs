{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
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
import Prelude (Bool (..), Int)

import Defs (Prop)
import Dependent.XTT (
    CoeI,
    ConstL,
    EndpointsL,
    I (..),
    PathAt,
    PathTransport (..),
    coePath,
    funExtPath,
    id (..),
    not (..),
    substPath,
    (.) (..),
    type (:~>:) (..),
 )
import UncheckedDefs (uncheckedNot (..))

-- | False ground path: @'True :~>: 'False@ is uninhabited.
badBoolPath :: 'True :~>: 'False
badBoolPath = ReflPath

-- | False function path: @not@ is not pointwise equal to @id@.
badNotPathId :: not :~>: id
badNotPathId = funExtPath go
  where
    go :: foreach (b :: Bool) -> not b :~>: id b
    go True = ReflPath
    go False = ReflPath

-- | Mismatched boundary: @PathAt ('ReflPath :: 'True :~>: 'True) 'I0@ is @'True@, not @'False@.
badPathAtWrongEnd :: PathAt ('ReflPath :: 'True :~>: 'True) 'I0 :~: 'False
badPathAtWrongEnd = Refl

-- | Wrong 'CoeI' target: @CoeI (ConstL Bool) 'I0 'I1 'True@ reduces to @'True@, not @'False@.
badCoeITarget :: CoeI (ConstL Bool) 'I0 'I1 'True :~: 'False
badCoeITarget = Refl

-- | Non-constant line coercion @EndpointsL Bool Int@ from @'I0@ to @'I1@ must be rejected.
badXttCoeEndpoints :: Bool -> Int
badXttCoeEndpoints = coePath @(EndpointsL Bool Int) @'I0 @'I1

-- | Boundary-sensitive exactness must reject equating paths with different endpoints.
badPathUipDiffEndpoints ::
    ('ReflPath :: 'True :~>: 'True)
        :~~: ('ReflPath :: 'False :~>: 'False)
badPathUipDiffEndpoints = HRefl

-- | Direct 'PathTransport' without an in-scope 'PathGiven' witness must be rejected.
badTransportWithoutGiven :: Prop (not . not) -> Prop id
badTransportWithoutGiven px = case pathTransportCo @Prop @(not . not) @id of Refl -> px

-- | Under @strict-total@, transport across an unchecked function must be rejected.
badStrictTotalUnchecked :: Prop (uncheckedNot . uncheckedNot) -> Prop id
badStrictTotalUnchecked = substPath pf
  where
    pf :: (uncheckedNot . uncheckedNot) :~>: id
    pf = funExtPath go

    go :: foreach (b :: Bool) -> (uncheckedNot . uncheckedNot) b :~>: id b
    go True = ReflPath
    go False = ReflPath
