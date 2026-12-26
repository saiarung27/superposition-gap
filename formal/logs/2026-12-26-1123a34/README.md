# Logs of the Lean check, 26 December 2026 (UTC), commit 1123a34

This check is for Theorems L, M and N. It runs over the whole folder, so it covers the earlier results again. All four logs come from one run of `../../verify.sh`, one step after the other. All four end with exit code 0.

| File | What ran | Result |
|---|---|---|
| [`build.log`](build.log) | `lake build -v` from an empty build folder for this project | "Build completed successfully (18629 jobs)" |
| [`axioms.log`](axioms.log) | `./axioms.sh` | no axiom other than `propext`, `Classical.choice`, `Quot.sound`; no difference to `expected-axioms.txt` |
| [`replay.log`](replay.log) | `./replay.sh`: export and `leanchecker` | "all 76 results accepted"; seven are new, all in `SuperGap.One` |
| [`run-sh.log`](run-sh.log) | `./run.sh`: a second build without Lake | "all 82 files ok" |

- Lean sources: commit 1123a34dabb526e7e0cea4c1ad4f9a119ee5daba, no uncommitted change; git tree of `formal/SuperGap`: 1743ccb74c9b906331f546d55da29992b4140cb6.
- Mathlib and the other packages were already built (from the Mathlib cache, in a folder that was used before) and were not rebuilt here.
- After the run, local folder names in the logs were replaced by `<packages>` and `<other build folder>`. Nothing else was changed.
