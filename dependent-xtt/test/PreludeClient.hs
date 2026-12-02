{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE ExplicitNamespaces #-}
{-# LANGUAGE ListTuplePuns #-}
{-# LANGUAGE TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.XTT #-}

{- | Separate-module client exercising ergonomic @(not . not) :~>: id@ directly
with standard @Prelude@ functions (@not@, @(.)@, @id@) under the default
POPL 2006 @moral@ policy, using strictly reflection-free explicit transport.
-}
module PreludeClient (
    preludeNotNotPath,
    preludeTransport,
    preludeTransportSym,
    preludeTransportAlias,
) where

import Prelude (Bool (..), id (..), not (..), (.) (..))

import Defs (Prop)
import Dependent.XTT (
    Path,
    funExtPath,
    substPath,
    substPathSym,
    type (:~>:) (..),
 )

-- | Cubical function path using standard @Prelude@ @not@, @(.)@, @id@.
preludeNotNotPath :: (not . not) :~>: id
preludeNotNotPath = funExtPath go
  where
    go :: foreach (b :: Bool) -> (not . not) b :~>: id b
    go True = ReflPath
    go False = ReflPath

-- | Direct reflection-free transport using @Prelude@ functions.
preludeTransport :: Prop (not . not) -> Prop id
preludeTransport = substPath preludeNotNotPath

-- | Symmetric reflection-free transport.
preludeTransportSym :: Prop id -> Prop (not . not)
preludeTransportSym = substPathSym preludeNotNotPath

-- | Explicit transport taking the prefix 'Path' alias.
preludeTransportAlias :: Path (not . not) id -> Prop (not . not) -> Prop id
preludeTransportAlias = substPath
