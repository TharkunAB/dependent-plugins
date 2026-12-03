{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeOperators #-}

module GuardedProductivity where

import Data.Type.Equality ((:~:) (Refl))
import Data.Void (Void)

data Stream a = Cell a (Stream a)

{-# NOINLINE ones #-}
ones :: Stream Bool
ones = Cell True ones

{-# NOINLINE alternating #-}
alternating :: Stream Bool
alternating = Cell True alternate

{-# NOINLINE alternate #-}
alternate :: Stream Bool
alternate = Cell False alternating

badHead :: Stream Bool
badHead = Cell undefined badHead

aliasCycle :: Stream Bool
aliasCycle = aliasCycle

data StrictStream a = StrictCell a !(StrictStream a)

strictTail :: StrictStream Bool
strictTail = StrictCell True strictTail

newtype NewStream = NewCell NewStream

newtypeLoop :: NewStream
newtypeLoop = NewCell newtypeLoop

seqLoop :: Stream Bool
seqLoop = seq seqLoop (Cell True seqLoop)

destructorLoop :: Stream Bool
destructorLoop = Cell True (case destructorLoop of Cell _ rest -> rest)

-- Structural descent applies to finite input. This stream type has no finite value.
eliminate :: Stream Bool -> Void
eliminate (Cell _ rest) = eliminate rest

emptyWitness :: Void
emptyWitness = eliminate ones

{-# NOINLINE prove #-}
prove :: Stream Bool -> Int :~: Int
prove (Cell True rest) = prove rest
prove (Cell False _) = Refl

useProof :: Int
useProof = case prove ones of Refl -> 42
