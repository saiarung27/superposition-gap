#!/bin/bash
# Export the main results of Theorems A to H, with everything they depend on, and check them again with the
# separate checker leanchecker. Run after `lake build`, in this directory.
set -euo pipefail
cd "$(dirname "$0")"
T="$(mktemp)"; trap 'rm -f "$T"' EXIT
check() { # module, name
  lake env leanexport "SuperGap.$1" -- "SuperGap.$2" > "$T"
  echo "$2: $(lake env leanchecker --from-export "$T" 2>&1 | tail -1)"
}
check Signed corollary4_signed
check SignedThreshold thresholdA_gen_bits
check SgnLimit thresholdA_bits
check SgnLimit thresholdB
for t in thresholdC_limit thresholdCS_limit thresholdD_limit thresholdD_upper sparse_fails sparseS_fails \
         thresholdCS_upper_net stacking Edge.stacking_sharp Edge.stacking_upper Sgn.sgn_sharp Sgn.sgn_upper; do
  check SgnLimit "$t"
done
for t in Edge.gates_sharp Edge.gates_upper; do check GateLimit "$t"; done
for t in one_layer_width one_layer_width_limit one_layer_bits one_layer_fails two_steps stacking_two_layers \
         two_layers_suffice least_depth_is_two; do check DepthMain "Depth.$t"; done
