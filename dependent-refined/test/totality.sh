#!/usr/bin/env bash
set -euo pipefail

compiler=$1
optimization=$2
fixtures=$(cd -- "$(dirname -- "$0")/fixtures" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"

flags=(-v0 -fforce-recomp "$optimization" -Wall -Werror -dcore-lint -dstg-lint
       -fplugin=Dependent.Plugin.Refined -package dependent-refined -package ghc-bignum)
plugin_provenance='total (plugin [Dependent.Plugin.Refined])'

cp "$fixtures"/RefinedTotalityProvider.hs .
"$compiler" "${flags[@]}" -fwrite-totality -fwrite-source-equations -ddump-totality \
  -c RefinedTotalityProvider.hs > provider.totality 2>&1 || { cat provider.totality; exit 1; }
for binding in countdown countdownProof proofForFive; do
  grep -Fx "$binding: $plugin_provenance" provider.totality
done
grep -E '^diverges: not total .*Dependent.Plugin.Refined.*non-decreasing recursive step' provider.totality
for binding in partialBase divergentBase otherOperator otherDictionary; do
  grep -E "^$binding: (unknown|not total)" provider.totality
done
"$compiler" --show-iface RefinedTotalityProvider.hi > provider.iface
{ test "$(grep -Fc "Totality: $plugin_provenance" provider.iface)" -ge 3; } || {
  grep -E "Totality:|^[[:space:]]+(countdown|proofForFive)" provider.iface
  exit 1
}
mv RefinedTotalityProvider.hs provider.source

cp "$fixtures"/RefinedTotalityClient.hs .
client_flags=(-fplugin-opt=Dependent.Plugin.Refined:strict-total -fwrite-totality
              -ddump-totality -ddump-stg-final)
"$compiler" "${flags[@]}" "${client_flags[@]}" -ferase-total-proofs \
  -c RefinedTotalityClient.hs -o Client.o > client-erased.dump 2>&1 || { cat client-erased.dump; exit 1; }
grep -Fx "crossModule: $plugin_provenance" client-erased.dump
if grep -Eq 'RefinedTotalityProvider\.(\$w)?proofForFive' client-erased.dump; then
  cat client-erased.dump
  exit 1
fi
"$compiler" -v0 -package dependent-refined RefinedTotalityProvider.o Client.o -o test
./test

"$compiler" "${flags[@]}" "${client_flags[@]}" -fno-erase-total-proofs \
  -c RefinedTotalityClient.hs -o Client.o > client-retained.dump 2>&1 || { cat client-retained.dump; exit 1; }
grep -E 'RefinedTotalityProvider\.(\$w)?proofForFive' client-retained.dump || {
  cat client-retained.dump
  exit 1
}

cp "$fixtures"/RefinedTotalityDiverges.hs .
if "$compiler" "${flags[@]}" -fplugin-opt=Dependent.Plugin.Refined:strict-total \
  -c RefinedTotalityDiverges.hs > diverges.log 2>&1; then
  echo 'Expected strict-total to reject the diverging function.' >&2
  exit 1
fi
grep -E 'is not total|plugin-refuted' diverges.log || { cat diverges.log; exit 1; }

# The same obligation succeeds with an unknown verdict under moral mode.
sed 's/diverges/otherOperator/g' "$fixtures"/RefinedTotalityDiverges.hs > RefinedTotalityDiverges.hs
"$compiler" "${flags[@]}" -c RefinedTotalityDiverges.hs > unknown-moral.log 2>&1 || {
  cat unknown-moral.log
  exit 1
}
if "$compiler" "${flags[@]}" -fplugin-opt=Dependent.Plugin.Refined:strict-total \
  -c RefinedTotalityDiverges.hs > unknown-strict.log 2>&1; then
  echo 'Expected strict-total to reject the unknown verdict.' >&2
  exit 1
fi
grep -F 'has no totality proof' unknown-strict.log || { cat unknown-strict.log; exit 1; }

cp "$fixtures"/RefinedTotalityRule.hs .
"$compiler" "${flags[@]}" -fwrite-totality -ddump-totality -fenable-rewrite-rules \
  -c RefinedTotalityRule.hs > rule.log 2>&1 || { cat rule.log; exit 1; }
grep -E '^rewritten: unknown' rule.log
