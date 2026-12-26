# Logs of the Lean check, 26 December 2026 (UTC), commit 2f9b78d

This check is for Theorems I and J. It runs over the whole folder, so it covers the earlier results again.

All four logs come from one run of `../../verify.sh` on a fresh clone of the branch, one step after the other. All
four end with exit code 0. The times are UTC. In US Eastern time the run was on the evening of 25 December.

| File | What ran | Result |
|---|---|---|
| [`build.log`](build.log) | `lake build -v` from an empty build folder | "Build completed successfully (18601 jobs)". 59 modules of this folder and the root file were compiled ("Built SuperGap..."). Mathlib was not compiled here: its files came from the Mathlib cache ("Replayed") |
| [`axioms.log`](axioms.log) | `./axioms.sh`: the `*Axioms.lean` files | 93 `#print axioms` commands, 93 results. 92 use `propext`, `Classical.choice`, `Quot.sound`; one, `write_products`, uses `propext` only. No other axiom. No difference to [`expected-axioms.txt`](../../expected-axioms.txt) |
| [`replay.log`](replay.log) | `./replay.sh`: export and `leanchecker` | 60 results accepted. Six are new: `Typ.fraction_le`, `Typ.most_permutations_fail`, `Typ.chain`, `Typ.changing_formats`, `And2.and_step`, `And2.and_two_layers` |
| [`run-sh.log`](run-sh.log) | `./run.sh`: a second build without Lake | "all 66 files ok" |

## Versions

- Lean sources: commit 2f9b78de6210cc1bf83db568d6f45483d5218bdb, no uncommitted change. The git tree of `formal/SuperGap` is
  22b947f4f8296b666c4ce1efa25b282c3aac1081. The scripts are those of the same commit.
- Lean 4.38.0-rc2, Mathlib 3b556f815b813d7d43e156c4ffc2c07abb413ce0 as in `lake-manifest.json`.
- Linux x86_64, 2 cores, 16 GB of memory. The whole run took 33 minutes.

## How to reproduce

With Lean installed by [elan](https://github.com/leanprover/elan), and with git and python3:

```sh
git checkout 2f9b78d && cd formal
./verify.sh            # writes logs/new, ends with "all steps passed" and exit code 0
```

The order of the lines in `build.log` and all times can differ.

## Limits

- `leanchecker` runs Lean's own kernel on the exported proofs. It is a second check, not a second kernel. It accepts axioms, so the axiom
  list is checked separately.
- `replay.log` covers the main results, with everything they depend on.
- The logs show that the Lean statements are proved. Whether the statements say what the text says must be judged by reading them.
- In the logs, local folders are replaced by `<repo>`, `<lean>`, `<home>` and `<upstream>` (a folder name in a log line that comes from another project's cache).
  Nothing else was changed.

The logs of the experiments are in [`programs/depth/logs/2026-12-26-2f9b78d`](../../../programs/depth/logs/2026-12-26-2f9b78d).
