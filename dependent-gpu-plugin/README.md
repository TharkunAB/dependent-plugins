# dependent-gpu-plugin

GHC Core-to-Core plugin (`Dependent.Plugin.GoI`) and logical-mode entry points
(`Dependent.GoI`) that compile ordinary Dependent Haskell `%L` functions at
compile time into static Geometry of Interaction and Lafont Interaction Net
programs executed via `dependent-gpu` (`CUDA`, `AVX512`, `WebGPU`, `DeltaVM`,
or pure `CPU`).

## Usage

```haskell
{-# LANGUAGE LogicalTypes #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.GoI #-}

import Data.Word (Word32)
import Dependent.GoI
import GHC.TerminationMode (L)

poly :: Word32 -> Word32
poly x = let y = x * 3 + 5 in y * y + x

notL :: Bool %L -> Bool
notL True = False
notL False = True

main :: IO ()
main = do
    y <- runViaGoI poly 7
    ys <- runViaGoIBatchWith defaultGoIConfig{goiBackend = CUDA} poly [1, 2, 3, 4]
    b <- runViaGoILBool notL True
    print (y, ys, b)
```

## Plugin Options

Enable options with `-fplugin-opt=Dependent.Plugin.GoI:<opt>`:

- `primops` (default): allow hardware 32-bit `Word32`/`Int` arithmetic and conditionals.
- `pure`: restrict compilation to pure `CON`/`DUP`/`ERA` combinators (`Bool`, `Nat`, pairs, lists, trees) and reject hardware arithmetic at compile time.
- `superopt`: run linear beta/let contraction and dead-definition pruning at compile time before splicing the static template.
- `trace`: print compile-time rewrite diagnostics to stderr.
