#!/bin/bash
# Compile every file of this folder with plain `lean` against an existing Mathlib checkout, without Lake, and
# stop at the first error. This includes all *Axioms.lean files, whose output is printed, and the root file.
# usage: MATHLIB=/path/to/mathlib4 ./run.sh [File ...]     (lean and lake on PATH, versions as in lean-toolchain)
# With no File: starts from an empty output folder and compiles everything.
# Without a local Mathlib use ./verify.sh, or:  lake exe cache get && lake build
set -euo pipefail
: "${MATHLIB:?set MATHLIB to a built Mathlib checkout}"
HERE="$(cd "$(dirname "$0")" && pwd)"; OUT="${OUT:-$HERE/.out}"; mkdir -p "$OUT/SuperGap"
P="$(cd "$MATHLIB" && lake env printenv LEAN_PATH)"
cd "$HERE"
FILES=(Count Gates Decode Random Lower Dict Main Circuit Build Size Hash Stage DictNet Designed And Cor Signed SignedAxioms
  Threshold ThresholdB ThresholdC ThresholdProb ThresholdCLoad ThresholdCMain ThresholdCNet SignedThreshold
  SignedThresholdMain SharpDecode SharpProb SharpMain SharpNet SharpEst SharpLimit SignedLimit SharpNeg ThresholdAxioms
  Final StackPar StackSem StackBlock StackLimit EdgeSem EdgeBlock EdgeLimit StackAxioms SgnDet SgnProb SgnNet SgnLimit
  SgnAxioms GateBlock GateLimit GateAxioms DepthLower DepthBits DepthLimit DepthUpper DepthMain DepthAxioms
  TypicalCount TypicalStep TypicalMain AndUpper AndMain TypicalAxioms
  ResProb ResNet ResMain ResFinal ResAny ResNoise ResAxioms
  OneCert OneProb OneStep OneMain OneClean OneDense OneLimit OneBound OneAxioms Axioms)
ALL=1
if [ $# -gt 0 ]; then FILES=("$@"); ALL=0; fi
if [ $ALL = 1 ]; then
  # the list above must contain every file of the folder
  if ! diff <(printf '%s\n' "${FILES[@]}" | sort) <(ls SuperGap/*.lean | xargs -n1 basename | sed 's/\.lean$//' | sort); then
    echo "FAILED: the file list in run.sh does not match SuperGap/*.lean"; exit 1
  fi
  rm -f "$OUT"/SuperGap/*.olean
fi
# $OUT comes first, so that no other compiled copy of SuperGap is used
export LEAN_PATH="$OUT:$P"
for f in "${FILES[@]}"; do lean -o "$OUT/SuperGap/$f.olean" "SuperGap/$f.lean"; echo "$f ok"; done
if [ $ALL = 1 ]; then
  lean SuperGap.lean; echo "root import ok"
  echo "all ${#FILES[@]} files ok"
fi
