# Logs of the Lean check, 26 December 2026 (UTC), commit 281e029

This check is for Theorem K. It runs over the whole folder, so it covers the earlier results again.

All four logs come from one run of `../../verify.sh` on a clean clone, one step after the other. All four end with exit code 0. The times are UTC. In US Eastern time the run was on the
evening of 25 December.

| File | What ran | Result |
|---|---|---|
| [`build.log`](build.log) | `lake build -v` from an empty build folder | "Build completed successfully (18613 jobs)". 65 modules of this folder and the root file were compiled ("Built SuperGap..."). Mathlib was not compiled here: its files came from the Mathlib cache ("Replayed") |
| [`axioms.log`](axioms.log) | `./axioms.sh`: the `*Axioms.lean` files | 102 `#print axioms` commands, 102 results. 101 use `propext`, `Classical.choice`, `Quot.sound`; one, `write_products`, uses `propext` only. No other axiom. No difference to `expected-axioms.txt` of that commit |
| [`replay.log`](replay.log) | `./replay.sh`: export and `leanchecker` | 69 results accepted. Nine are new: `good_stack`, `one_hidden`, `one_hidden_perm`, `good_ren`, `any_list`, `any_list_and`, `size_le`, `clean_step`, `clean_stack`, all in `SuperGap.Res` |
| [`run-sh.log`](run-sh.log) | `./run.sh`: a second build without Lake | "all 73 files ok" |

## Versions

- Lean sources: commit 281e0295acd8fc81b029e869f82a4f3c15663040, no uncommitted change. The git tree of `formal/SuperGap` is 60891e24bf35dc3e24fcbe4c24d4a8a037f2d84f. The scripts are those of the same commit.
- Lean 4.38.0-rc2, Mathlib 3b556f815b813d7d43e156c4ffc2c07abb413ce0 as in `lake-manifest.json`.
- Linux x86_64, 2 cores, 16 GB of memory. The whole run took 43 minutes, with other programs running at the same time.

## How to reproduce

With Lean installed by [elan](https://github.com/leanprover/elan), and with git and python3:

```sh
git checkout 281e029 && cd formal
./verify.sh            # writes logs/new, ends with "all steps passed" and exit code 0
```

The order of the lines in `build.log` and all times can differ.

## Limits

- `leanchecker` runs Lean's own kernel on the exported proofs. It is a second check, not a second kernel. It accepts axioms, so the axiom list is checked separately.
- `replay.log` covers the main results, with everything they depend on.
- The logs show that the Lean statements are proved. Whether the statements say what the text says must be judged by reading them.
- In the logs, local folders are replaced by `<repo>`, `<lean>`, `<home>` and `<upstream>`. Nothing else was changed.

The logs of the experiments are in [`programs/depth/logs/2026-12-26-theorem-K`](../../../programs/depth/logs/2026-12-26-theorem-K).
