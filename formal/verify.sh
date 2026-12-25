#!/bin/bash
# The whole check, one step after the other, with a log for each step.
# usage: ./verify.sh [LOGDIR]      (default: logs/new; lean, lake, git and python3 on PATH)
#   build.log   lake build from an empty build folder (Mathlib itself comes from its cache)
#   axioms.log  ./axioms.sh
#   replay.log  ./replay.sh
#   run-sh.log  ./run.sh, a second build of all files without Lake
# Needs about 8 GB of disk and 8 GB of memory. Exit code 0 only if every step passed.
set -uo pipefail
cd "$(dirname "$0")"
D="${1:-logs/new}"; mkdir -p "$D"; D="$(cd "$D" && pwd)"
ROOT="$(git rev-parse --show-toplevel)"; TOOLS="$(lean --print-prefix)"
FAIL=0
scrub() { sed -u -e "s#$ROOT#<repo>#g" -e "s#$TOOLS#<lean>#g" -e "s#$HOME#<home>#g" -e "s#/Users/[^/ ]*#<upstream>#g"; }
step() { # log file, command as shown and run
  local log="$D/$1" t0 rc; shift; t0=$(date +%s)
  {
    echo "command:       $*   (in formal/)"
    echo "started:       $(date -u '+%Y-%m-%d %H:%M:%S UTC')"
    echo "git head:      $(git rev-parse HEAD)"
    echo "Lean sources:  git tree $(git rev-parse HEAD:formal/SuperGap); uncommitted changes in .lean files: $(git status --porcelain -- '*.lean' | wc -l)"
    echo "scripts:       $(for f in verify.sh axioms.sh replay.sh run.sh expected-axioms.txt; do printf '%s %s  ' "$f" "$(git hash-object "$f" | cut -c1-12)"; done)(git blob ids)"
    echo "toolchain:     $(lean --version)"
    echo "Mathlib:       $(git -C .lake/packages/mathlib rev-parse HEAD) (manifest: $(sed -n 's/.*"rev": "\(.*\)".*/\1/p' lake-manifest.json | head -1))"
    echo "----"
  } 2>&1 | scrub > "$log"
  bash -c "$*" 2>&1 | scrub >> "$log"; rc=${PIPESTATUS[0]}
  { echo "----"; echo "finished:      $(date -u '+%Y-%m-%d %H:%M:%S UTC')"; echo "wall time:     $(( $(date +%s) - t0 )) s"; echo "exit code:     $rc"; } >> "$log"
  echo "$(basename "$log"): exit code $rc"
  [ $rc = 0 ] || FAIL=1
}
lake exe cache get > /dev/null || { echo "FAILED: could not get Mathlib"; exit 1; }
rm -rf .lake/build
step build.log  "lake build -v"
step axioms.log "./axioms.sh"
step replay.log "./replay.sh"
step run-sh.log 'MATHLIB="$PWD" ./run.sh'
[ $FAIL = 0 ] && echo "all steps passed" || echo "FAILED"
exit $FAIL
