{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.OTT #-}

{- | Separate-module client exercising ergonomic @(not . not) :~=: id@ directly
with standard @Prelude@ functions (@not@, @(.)@, @id@) under the default
POPL 2006 @moral@ policy, using strictly reflection-free explicit transport.
-}
module PreludeClient (
    preludeNotNotId,
    preludeTransport,
    preludeTransportSym,
    preludeTransportAlias,
) where

import Prelude (Bool (..), id (..), not (..), (.) (..))

import Defs (Prop)
import Dependent.OTT (
    ObsEq,
    funext,
    substObs,
    substObsSym,
    type (:~=:) (..),
 )

-- | Observational function equality using standard @Prelude@ @not@, @(.)@, @id@.
preludeNotNotId :: (not . not) :~=: id
preludeNotNotId = funext go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~=: id b
    go True = MkObsEq ()
    go False = MkObsEq ()

-- | Direct reflection-free transport using @Prelude@ functions.
preludeTransport :: Prop (not . not) -> Prop id
preludeTransport = substObs preludeNotNotId

-- | Symmetric reflection-free transport.
preludeTransportSym :: Prop id -> Prop (not . not)
preludeTransportSym = substObsSym preludeNotNotId

-- | Explicit transport taking the prefix 'ObsEq' alias.
preludeTransportAlias :: ObsEq (not . not) id -> Prop (not . not) -> Prop id
preludeTransportAlias = substObs
