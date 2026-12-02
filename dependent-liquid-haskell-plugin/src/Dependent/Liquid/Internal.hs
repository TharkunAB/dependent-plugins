{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FieldSelectors #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeFamilies #-}

{- |
Module      : Dependent.Liquid.Internal
Description : Core proof alias and solver configuration types
License     : BSD-3-Clause
Maintainer  : mpg@mpg.is

Shared 'Proof' type synonym, 'LiquidConfig' parameters, and configuration
modifiers used by "Dependent.Liquid" and "Dependent.Plugin.Liquid".
-}
module Dependent.Liquid.Internal (
    Proof,
    LiquidConfig (..),
    DefaultLiquidConfig,
    defaultLiquidConfig,
    setPleFuel,
    setTimeoutMs,
) where

import Numeric.Natural (Natural)

{- | Unit carrier for Liquid Haskell equational proofs.
Defining 'Proof' here with @-XListTuplePuns@ makes 'Proof' usable identically
in modules with or without @-XListTuplePuns@ under @-XDependentTypes@.
-}
type Proof = ()

-- | Scalar configuration parameters for PLE unfolding and Z3 query execution.
data LiquidConfig = LiquidConfig
    { lcPleFuel :: Natural
    -- ^ Maximum number of Proof by Logical Evaluation (PLE) unfolding rounds (default: @8@).
    , lcTimeoutMs :: Natural
    -- ^ Per-query Z3 solver timeout in milliseconds (default: @2000@).
    }
    deriving (Eq, Ord, Show, Read)

{- | Stuck closed type family representing the active plugin configuration
('defaultLiquidConfig' overridden by any CLI @-fplugin-opt@ flags).
-}
type family DefaultLiquidConfig :: LiquidConfig where

-- | Default solver configuration (@lcPleFuel = 8@, @lcTimeoutMs = 2000@).
defaultLiquidConfig :: LiquidConfig
defaultLiquidConfig = LiquidConfig 8 2000

-- | Set 'lcPleFuel' on a 'LiquidConfig'.
setPleFuel :: Natural -> LiquidConfig -> LiquidConfig
setPleFuel fuel (LiquidConfig _ tmo) = LiquidConfig fuel tmo

-- | Set 'lcTimeoutMs' on a 'LiquidConfig'.
setTimeoutMs :: Natural -> LiquidConfig -> LiquidConfig
setTimeoutMs tmo (LiquidConfig fuel _) = LiquidConfig fuel tmo
