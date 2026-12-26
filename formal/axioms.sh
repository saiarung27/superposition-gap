#!/bin/bash
# Print the axioms of every result listed in the *Axioms.lean files (run after `lake build`) and compare:
#  1. there is one line of output for each `#print axioms` command;
#  2. no axiom other than propext, Classical.choice and Quot.sound occurs;
#  3. the output equals expected-axioms.txt.
set -euo pipefail
cd "$(dirname "$0")"
T="$(mktemp)"; trap 'rm -f "$T"' EXIT
for f in SuperGap/*Axioms.lean; do
  echo "== $f" >> "$T"
  # one result per line; a failing `lean` stops the script
  R="$(lake env lean "$f")" || { echo "$R"; echo "FAILED: lean $f"; exit 1; }
  printf '%s\n' "$R" | tr '\n' ' ' | sed -e "s/  */ /g" -e "s/\] */]\n/g" -e "s/any axioms */any axioms\n/g" >> "$T"
done
cat "$T"; echo
want=$(cat SuperGap/*Axioms.lean | grep -c '^#print axioms'); have=$(grep -c "^'.*axioms" "$T")
echo "print commands: $want, results: $have"
[ "$want" = "$have" ] || { echo "FAILED: number of results"; exit 1; }
echo "axioms that occur, with the number of results that use them:"
grep -o '\[.*\]' "$T" | tr -d '[] ' | tr ',' '\n' | sort | uniq -c
if grep -o '\[.*\]' "$T" | tr -d '[] ' | tr ',' '\n' | grep -vxE 'propext|Classical\.choice|Quot\.sound'; then
  echo "FAILED: other axioms occur"; exit 1
fi
echo "diff expected-axioms.txt output:"
diff expected-axioms.txt "$T" || { echo "FAILED: output differs from expected-axioms.txt"; exit 1; }
echo "no difference"
