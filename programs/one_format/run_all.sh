#!/bin/bash
# Runs the experiments of this folder and writes one log for each. usage: ./run_all.sh LOGDIR [GPT2_WEIGHTS]   (gcc, numpy, torch; about 1.5 hours on two cores)
# ONLY="name ..." runs just these.
# GPT2_WEIGHTS: model.safetensors of openai-community/gpt2 on Hugging Face; without it the last experiment is skipped and the script says so.
set -uo pipefail; cd "$(dirname "$0")"; mkdir -p "$1"; D="$(cd "$1" && pwd)"; G="${2:-}"; [ -n "$G" ] && G="$(realpath "$G")"; FAIL=0; ROOT="$(git rev-parse --show-toplevel)"
scrub() { sed -u -e "s#$D#LOGDIR#g" -e "s#${G:-@none@}#GPT2_WEIGHTS#g" -e "s#$ROOT#<repo>#g" -e "s#$HOME#<home>#g" -e "s#/home/[^/ ]*#<home>#g"; }
job() { local n="$1"; if [ -n "${ONLY:-}" ] && [[ " $ONLY " != *" $n "* ]]; then return; fi; local t=$(date +%s) rc; shift; { echo "command:  $*   (in programs/one_format)"; echo "started:  $(date -u '+%F %T UTC')"
    echo "git head: $(git rev-parse HEAD); uncommitted changes here: $(git status --porcelain -- . ':!logs' | wc -l)"
    echo "versions: $(python3 -c 'import platform,numpy,torch;print("Python",platform.python_version(),"numpy",numpy.__version__,"torch",torch.__version__)'), $(gcc --version | head -1)"; echo ----; } | scrub > "$D/$n.log"
  bash -c "$*" 2>&1 | scrub >> "$D/$n.log"; rc=${PIPESTATUS[0]}; { echo ----; echo "wall time: $(( $(date +%s)-t )) s"; echo "exit code: $rc"; } >> "$D/$n.log"; echo "$n: exit code $rc"; [ $rc = 0 ] || FAIL=1; }
gcc -O3 -march=native -ffast-math -fopenmp sizes.c -o sizes -lm || exit 1
job sizes_one_active 'for x in "1024 4 38" "4096 4 85" "16384 4 190" "65536 5 343"; do ./sizes $x 1 1 3000; done'
job sizes_two_active 'for x in "1024 4 95" "4096 4 237" "16384 4 592"; do ./sizes $x 2 1 1500; done; echo "from random weights:"; for x in "4096 4 256" "16384 4 700"; do RANDOM_START=1 ./sizes $x 2 1 2000; done'
job programs_reshuffle 'for e in 0 0.01 0.03; do python3 programs.py perm 1024 4 64 1 1000 200 $e 1 .1; done'
job programs_gates 'python3 programs.py gates 512 12 192 2 100 400 0 1 .25'
job training_before 'python3 train_two.py free 256 256 1024 2 4000 0; python3 train_two.py format 256 256 1024 2 4000 0'
job training_traced 'INIT=1 python3 train_two.py format 256 256 1024 2 4000 0; INIT=1 HARD=4096 python3 train_two.py format 256 256 1024 2 4000 0; TIE=1 python3 train_two.py format 256 256 1024 2 4000 0; TIE=1 STE=1 python3 train_two.py format 256 512 2048 2 4000 0 4 .01; INIT=1 ADV=2 python3 train_two.py free 256 256 1024 2 4000 0'
job training_causes 'python3 diagnose.py format 256 256 1024 2 4000 0 4 .03; python3 diagnose.py free 256 256 1024 2 4000 0 4 .03; ./sizes 256 4 64 2 0 3000'
job training_free 'INIT=1 python3 train_two.py free 256 256 1024 2 4000 0; OWN=8 python3 train_two.py free 256 256 1024 2 4000 0; OWN=8 python3 train_two.py format 256 256 1024 2 4000 0; INIT=1 OWN=8 python3 train_two.py free 256 256 1024 2 4000 0'
job sizes_three_active 'for x in "16384 4 900" "65536 4 1800"; do ./sizes $x 3 1 1500; done'
job training_after 'export TIE=1; for s in 0 1 2; do INNER=.1 python3 train_two.py format 256 256 1024 2 20000 $s 4 .003; done; for s in 0 1 2; do INNER=.1 python3 train_two.py format 256 512 2048 2 4000 $s 4 .01; done; ETEST=.02 INNER=.08 python3 train_two.py format 256 512 2048 2 4000 0 4 .01'
if [ -n "$G" ]; then job gpt2_errors "python3 gpt2_errors.py $G $D/gpt2_errors.csv 16 40"; else echo "gpt2_errors: SKIPPED, no weights given"; fi
[ $FAIL = 0 ] && echo "all runs ended with exit code 0" || { echo "FAILED"; exit 1; }
