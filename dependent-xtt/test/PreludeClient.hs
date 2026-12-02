{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.XTT #-}

{- | Separate-module client exercising ergonomic @(not . not) :~>: id@ directly
with standard @Prelude@ functions (@not@, @(.)@, @id@) under the default
POPL 2006 @moral@ policy, with zero manual type applications.
-}
module PreludeClient (
    preludeNotNotPath,
    preludeTransport,
    preludeTransportSym,
    preludeTransportBare,
) where

import Prelude (Bool (..), id (..), not (..), (.) (..))

import Defs (Prop)
import Dependent.XTT (
    Path,
    funExtPath,
    substPath,
    substPathSym,
    withPath,
    type (:~>:) (..),
 )

-- | Cubical function path using standard @Prelude@ @not@, @(.)@, @id@.
preludeNotNotPath :: (not . not) :~>: id
preludeNotNotPath = funExtPath go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~>: id b
    go True = ReflPath
    go False = ReflPath

-- | Direct transport using @Prelude@ functions without manual type applications.
preludeTransport :: Prop (not . not) -> Prop id
preludeTransport = substPath preludeNotNotPath

-- | Symmetric transport without manual type applications.
preludeTransportSym :: Prop id -> Prop (not . not)
preludeTransportSym = substPathSym preludeNotNotPath

-- | Bare transport using the prefix 'Path' alias and 'withPath'.
preludeTransportBare :: Path (not . not) id -> Prop (not . not) -> Prop id
preludeTransportBare eq px = withPath eq px
