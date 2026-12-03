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
"$compiler" "${flags[@]}" -fwrite-totality -ddump-totality -ddump-rule-firings -fenable-rewrite-rules \
  -c RefinedTotalityRule.hs > rule.log 2>&1 || { cat rule.log; exit 1; }
grep -E '^rewritten: unknown' rule.log
grep -E '^rewrittenMeasure: unknown' rule.log
if [[ $optimization == -O2 ]]; then
  grep -F 'Rule fired: reverse countdown' rule.log || { cat rule.log; exit 1; }
fi

sed '/^{-# RULES /d' "$fixtures"/RefinedTotalityRule.hs > RefinedTotalityRule.hs
"$compiler" "${flags[@]}" -ddump-totality -fenable-rewrite-rules \
  -c RefinedTotalityRule.hs > no-rule.log 2>&1 || { cat no-rule.log; exit 1; }
grep -Fx "rewrittenMeasure: $plugin_provenance" no-rule.log || { cat no-rule.log; exit 1; }

cp "$fixtures"/RefinedMeasureProvider.hs .
"$compiler" "${flags[@]}" -fwrite-totality -ddump-totality \
  -c RefinedMeasureProvider.hs > measure.totality 2>&1 || { cat measure.totality; exit 1; }
for binding in weighted lexicographic left right forks measureProof proofForFuel; do
  grep -Fx "$binding: $plugin_provenance" measure.totality
done
"$compiler" --show-iface RefinedMeasureProvider.hi > measure.iface
test "$(grep -Fc "Totality: $plugin_provenance" measure.iface)" -ge 5
mv RefinedMeasureProvider.hs measure.source

cp "$fixtures"/RefinedMeasureClient.hs .
"$compiler" "${flags[@]}" "${client_flags[@]}" -ferase-total-proofs \
  -c RefinedMeasureClient.hs -o MeasureClient.o > measure-erased.dump 2>&1 || { cat measure-erased.dump; exit 1; }
grep -Fx "crossModule: $plugin_provenance" measure-erased.dump
if grep -Eq 'RefinedMeasureProvider\.(\$w)?proofForFuel' measure-erased.dump; then
  cat measure-erased.dump
  exit 1
fi
"$compiler" -v0 -package dependent-refined RefinedMeasureProvider.o MeasureClient.o -o test-measure
./test-measure

"$compiler" "${flags[@]}" "${client_flags[@]}" -fno-erase-total-proofs \
  -c RefinedMeasureClient.hs -o MeasureClient.o > measure-retained.dump 2>&1 || { cat measure-retained.dump; exit 1; }
grep -E 'RefinedMeasureProvider\.(\$w)?proofForFuel' measure-retained.dump || {
  cat measure-retained.dump
  exit 1
}

cp "$fixtures"/RefinedMeasureNegative.hs .
"$compiler" "${flags[@]}" -fwrite-totality -ddump-totality \
  -fplugin-opt=Dependent.Plugin.Refined:measure=Fuel/Done:0/Heavy:2+1@0/Light:1+1@0 \
  -fplugin-opt=Dependent.Plugin.Refined:measure=Invalid/Seed:0/Extend:-1+1@0 \
  -c RefinedMeasureNegative.hs > measure-negative.log 2>&1 || { cat measure-negative.log; exit 1; }
for binding in loopLeft loopRight boundLost helperCall malformedMeasure missingBranch; do
  grep -E "^$binding: (unknown|not total)" measure-negative.log || { cat measure-negative.log; exit 1; }
done

# Read each source verdict and the named proof call from a source-hidden client.
compile_ranks() {
  local provider=$1
  shift
  cp "$fixtures/$provider.hs" .
  "$compiler" "${flags[@]}" -dynamic-too -fwrite-totality -fwrite-source-equations \
    -ddump-totality -c "$provider.hs" > "$provider.log" 2>&1 || { cat "$provider.log"; exit 1; }
  for binding in "$@"; do
    grep -Fx "$binding: $plugin_provenance" "$provider.log" || { cat "$provider.log"; exit 1; }
  done
  mv "$provider.hs" "$provider.source"
}

check_rank_client() {
  local client=$1 provider=$2 proof=$3
  shift 3
  cp "$fixtures/$client.hs" .
  "$compiler" "${flags[@]}" "${client_flags[@]}" -ferase-total-proofs \
    -c "$client.hs" -o "$client.o" > "$client.erased" 2>&1 || { cat "$client.erased"; exit 1; }
  for binding in "$@"; do
    grep -Fx "$binding: $plugin_provenance" "$client.erased" || { cat "$client.erased"; exit 1; }
  done
  if grep -Eq "$provider\\.(\\\$w)?($proof)\\b" "$client.erased"; then cat "$client.erased"; exit 1; fi
  "$compiler" -v0 -package dependent-refined "$provider.o" "$client.o" -o "$client.check"
  "./$client.check"
  "$compiler" "${flags[@]}" "${client_flags[@]}" -fno-erase-total-proofs \
    -c "$client.hs" -o "$client.o" > "$client.retained" 2>&1 || { cat "$client.retained"; exit 1; }
  local name
  for name in ${proof//|/ }; do
    grep -Eq "$provider\\.(\\\$w)?$name\\b" "$client.retained" || { cat "$client.retained"; exit 1; }
  done
}

compile_ranks RefinedStructuralRanking shrinkDefault shrinkList shrinkTree leftSlot rightSlot
for binding in repeatSlotLeft repeatSlotRight partialPayload; do
  grep -E "^$binding: (unknown|not total)" RefinedStructuralRanking.log
done

compile_ranks RefinedNumericRanks intCountdown naturalCountdown primitiveNaturalCountdown \
  intCountdownProof naturalCountdownProof intProofForThree naturalProofForThree
for binding in wrapAtMaxBound unguardedNaturalSub negativeNaturalProof; do
  grep -E "^$binding: (unknown|not total)" RefinedNumericRanks.log
done
check_rank_client RefinedNumericClient RefinedNumericRanks 'intProofForThree|naturalProofForThree' importedInt importedNatural

compile_ranks RefinedHelperProvider log2 branching log2Proof proofForFour
check_rank_client RefinedHelperClient RefinedHelperProvider proofForFour importedLog2
compile_ranks RefinedHelperNegative usesIdentity
for binding in needsStrict usesPartial usesAssumed usesRewritten; do
  grep -E "^$binding: (unknown|not total)" RefinedHelperNegative.log
done
