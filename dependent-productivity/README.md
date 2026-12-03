# dependent-productivity

`Dependent.Plugin.Productivity` checks finite observations of closed local
stream producers. Use the Dependent Haskell GHC fork. The package is tested
with snapshot `85da58eb0a`.

Save this example as `Streams.hs`:

```haskell
module Streams (ones) where

data Stream a = Cell a (Stream a)

ones :: Stream Bool
ones = Cell True ones
```

With `dependent-productivity` registered in the compiler's package database,
compile to object code:

```sh
ghc -c Streams.hs -plugin-package dependent-productivity \
  -fplugin=Dependent.Plugin.Productivity \
  -fplugin-opt=Dependent.Plugin.Productivity:whole:ones
```

| Request | Guarantee |
| --- | --- |
| `spine:ones` | After any finite number of tail observations, the next cell is available. |
| `whole:ones` | The next cell is available and its head evaluates to `True` or `False`. |

Each successful request prints `Productivity checked` with its mode and
binding name. The command line rejects explicit requests under `-fno-code`.
In a reused GHC API session, require the success message for each request.

The checker follows local definitions in optimized Core. The requested
source binding must survive optimization. Its stream type must have one
ordinary constructor with two lazy fields, a `Bool` and a tail of the same
type. Each cycle must expose a cell before it recurs. Whole checks also
inspect local aliases for Boolean constructors. Calls, destructors and
rewrite rules on inspected bindings cause the check to fail when they
remain in Core. The checker requires the standard Core pipeline and works
on closed values defined in the current module.

The result applies to this compilation. The plugin preserves Core and
publishes no productivity evidence in interfaces. This check grants no
inductive totality verdict or authority to erase proofs.

## Tests

Use the same compiler to build the plugin and run its subprocess tests. Put
that compiler on `PATH` or set `GHC_UNDER_TEST` to its executable.

```sh
export GHC_UNDER_TEST=/path/to/ghc
cabal test dependent-productivity -w "$GHC_UNDER_TEST"
```

The test suite checks `-O0` and `-O2`, Core and STG lint, accepted and
rejected producers, source-name collisions, and the proof-erasure boundary.
