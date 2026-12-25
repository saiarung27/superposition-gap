#!/bin/bash
# Compile all files against an existing Mathlib checkout and stop at the first error.
# usage: MATHLIB=/path/to/mathlib4 ./run.sh [File ...]     (lean and lake on PATH, versions as in lean-toolchain)
# Without a local Mathlib use:  lake exe cache get && lake build && lake env lean SuperGap/Axioms.lean
set -euo pipefail
: "${MATHLIB:?set MATHLIB to a built Mathlib checkout}"
HERE="$(cd "$(dirname "$0")" && pwd)"; OUT="${OUT:-$HERE/.out}"; mkdir -p "$OUT/SuperGap"
P="$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
cd "$HERE"
[ $# -gt 0 ] || set -- Count Gates Decode Random Lower Dict Main Circuit Build Size Hash Stage DictNet Designed And Cor Signed SignedAxioms Threshold ThresholdB ThresholdC ThresholdProb ThresholdCLoad ThresholdCMain ThresholdCNet SignedThreshold SignedThresholdMain SharpDecode SharpProb SharpMain SharpNet SharpEst SharpLimit SignedLimit SharpNeg ThresholdAxioms Final StackPar StackSem StackBlock StackLimit EdgeSem EdgeBlock EdgeLimit StackAxioms SgnDet SgnProb SgnNet SgnLimit SgnAxioms GateBlock GateLimit GateAxioms Axioms
for f in "$@"; do LEAN_PATH="$P:$OUT" lean -o "$OUT/SuperGap/$f.olean" "SuperGap/$f.lean"; echo "$f ok"; done
[ -f "$OUT/SuperGap/GateLimit.olean" ] && LEAN_PATH="$P:$OUT" lean SuperGap.lean && echo "root import ok"
