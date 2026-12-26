#!/bin/bash
# Export the main results with everything they depend on, and check them again with the separate checker
# leanchecker. Run after `lake build`. Needs python3. Stops with an error at the first failure.
# leanchecker accepts axioms, so this has to be read together with axioms.sh.
set -euo pipefail
cd "$(dirname "$0")"
T="$(mktemp)"; trap 'rm -f "$T"' EXIT
N=0
check() { # module, names ...
  local mod="SuperGap.$1" rc=0 out; shift
  local names=("${@/#/SuperGap.}")
  echo "\$ lake env leanexport $mod -- ${names[*]}"
  lake env leanexport "$mod" -- "${names[@]}" > "$T"
  # leanexport ends with exit code 0 even if a name does not exist, so look for each theorem in the export
  python3 - "$T" "${names[@]}" <<'PY'
import json, sys
name, thms, n = {0: ""}, set(), 0
for line in open(sys.argv[1]):
    d = json.loads(line)
    if "str" in d or "num" in d:
        x = d.get("str") or d.get("num"); s = str(x.get("str", x.get("i")))
        name[d["in"]] = (name[x["pre"]] + "." + s).lstrip(".")
    elif "thm" in d: thms.add(name[d["thm"]["name"]]); n += 1
missing = [x for x in sys.argv[2:] if x not in thms]
if missing: sys.exit("FAILED: not in the export: " + " ".join(missing))
print(f"  export contains {n} theorems, among them all {len(sys.argv) - 2} named")
PY
  echo "\$ lake env leanchecker --from-export FILE"
  out="$(lake env leanchecker --from-export "$T" 2>&1)" || rc=$?
  printf '%s\n' "$out" | sed 's/^/  /'; echo "  exit code $rc"
  [ $rc = 0 ] && [ "$out" = "Lean default kernel accepts the solution" ] || { echo "FAILED: ${names[*]}"; exit 1; }
  N=$((N + ${#names[@]}))
}
echo "== paper: the results listed in SuperGap/Axioms.lean"
check Final $(sed -n 's/^#print axioms //p' SuperGap/Axioms.lean)
check Signed corollary4_signed
echo "== Theorem A";  check SignedThreshold thresholdA_gen_bits; check SgnLimit thresholdA_bits
echo "== Theorem B";  check SgnLimit thresholdB
echo "== Theorem C";  for t in thresholdC_limit thresholdCS_limit sparse_fails sparseS_fails; do check SgnLimit $t; done
echo "== Theorem D";  for t in thresholdD_limit thresholdD_upper; do check SgnLimit $t; done
echo "== Theorem E";  for t in stacking Edge.stacking_sharp Edge.stacking_upper; do check SgnLimit $t; done
echo "== Theorem F";  for t in Sgn.sgn_sharp Sgn.sgn_upper thresholdCS_upper_net; do check SgnLimit $t; done
echo "== Theorem G";  for t in Edge.gates_sharp Edge.gates_upper; do check GateLimit $t; done
echo "== Theorem H"
for t in one_layer_width one_layer_width_limit one_layer_bits one_layer_fails two_steps stacking_two_layers \
         two_layers_suffice least_depth_is_two; do check DepthMain Depth.$t; done
echo "== Theorem I"
for t in fraction_le most_permutations_fail chain changing_formats; do check TypicalMain Typ.$t; done
echo "== Theorem J";  for t in and_step and_two_layers; do check AndMain And2.$t; done
echo "== Theorem K"
for t in good_stack one_hidden one_hidden_perm good_ren any_list any_list_and size_le clean_step clean_stack; do
  check ResNoise Res.$t; done
echo "== Theorems L and M"
for t in exists_cert exists_good_keys one_layer_per_step two_layers_per_step one_layer_rotated; do check OneDense One.$t; done
echo "== Theorem N";  for t in exact_removal_count exact_removal_bound; do check OneBound One.$t; done
echo "all $N results accepted"
