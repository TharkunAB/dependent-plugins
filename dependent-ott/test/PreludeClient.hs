{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT #-}

{- | Separate-module client exercising ergonomic @(not . not) :~=: id@ directly
with standard @Prelude@ functions (@not@, @(.)@, @id@) under the default
POPL 2006 @moral@ policy, with zero manual type applications.
-}
module PreludeClient (
    preludeNotNotId,
    preludeTransport,
    preludeTransportSym,
    preludeTransportBare,
) where

import Prelude (Bool (..), id (..), not (..), (.) (..))

import Defs (Prop)
import Dependent.OTT (
    ObsEq,
    funext,
    substObs,
    substObsSym,
    withObsEq,
    type (:~=:) (..),
 )

-- | Observational function equality using standard @Prelude@ @not@, @(.)@, @id@.
preludeNotNotId :: (not . not) :~=: id
preludeNotNotId = funext go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~=: id b
    go True = MkObsEq ()
    go False = MkObsEq ()

-- | Direct transport using @Prelude@ functions without manual type applications.
preludeTransport :: Prop (not . not) -> Prop id
preludeTransport = substObs preludeNotNotId

-- | Symmetric transport without manual type applications.
preludeTransportSym :: Prop id -> Prop (not . not)
preludeTransportSym = substObsSym preludeNotNotId

-- | Bare transport using the prefix 'ObsEq' alias and 'withObsEq'.
preludeTransportBare :: ObsEq (not . not) id -> Prop (not . not) -> Prop id
preludeTransportBare eq px = withObsEq eq px
