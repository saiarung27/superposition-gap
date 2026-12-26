# Logs of the Lean check, 25 December 2026, commit 18eaa15

All four logs come from one run of `../../verify.sh` on a fresh clone of the branch, one step after the other. All
four end with exit code 0. The times are UTC.

| File | What ran | Result |
|---|---|---|
| [`build.log`](build.log) | `lake build -v` from an empty build folder | "Build completed successfully (18591 jobs)". 53 modules of this folder and the root file were compiled ("Built SuperGap..."). Mathlib was not compiled here: its files came from the Mathlib cache ("Replayed") |
| [`axioms.log`](axioms.log) | `./axioms.sh`: the seven `*Axioms.lean` files | 87 `#print axioms` commands, 87 results. 86 use `propext`, `Classical.choice`, `Quot.sound`; one, `write_products`, uses `propext` only. No other axiom. No difference to [`expected-axioms.txt`](../../expected-axioms.txt) |
| [`replay.log`](replay.log) | `./replay.sh`: export and `leanchecker` | 54 results accepted: the 28 results of the paper listed in `Axioms.lean`, and 26 main results of the extensions |
| [`run-sh.log`](run-sh.log) | `./run.sh`: a second build without Lake | all 60 files and the root file compiled |

## Versions

- Lean sources: commit 18eaa15c8dd71675fd80dea90a9a0d2cd800a978. The git tree of `formal/SuperGap` is
  936f86ee7cef72516ee681df41ed15966c0f5539, and no `.lean` file was changed. To compare with another commit:
  `git rev-parse COMMIT:formal/SuperGap`.
- The scripts are not those of 18eaa15. They were added or repaired for this run and committed together with
  the logs. Each log gives their git blob ids (`git hash-object FILE`).
- Lean 4.38.0-rc2, Mathlib 3b556f815b813d7d43e156c4ffc2c07abb413ce0 as in `lake-manifest.json`.
- Linux x86_64, 2 cores, 16 GB of memory. The whole run took 40 minutes.

## How to reproduce

With Lean installed by [elan](https://github.com/leanprover/elan), and with git and python3:

```sh
cd formal
./verify.sh            # writes logs/new, ends with "all steps passed" and exit code 0
```

The order of the lines in `build.log` and all times can differ. `axioms.log` and `replay.log` should agree except for
the first and last lines.

## What changed in the scripts, and why

- `run.sh` left out the `Depth*` files (Theorem H). It now stops if its list does not match the folder. It also
  looks in its own output folder first, so that no other compiled copy is used by accident.
- `replay.sh` printed only the last line of the checker and ignored its exit code. It also did not notice a wrong
  theorem name: `leanexport` ends with exit code 0 if a name does not exist, and `leanchecker` then accepts an export without the theorem.
  The script now stops on any failure and checks that every named theorem is in the export. The names in the old
  script all exist.
- `replay.sh` did not contain the 28 results of the paper. It does now.
- `axioms.sh`, `expected-axioms.txt` and `verify.sh` are new. The expected file was written from the names in the sources, with all three
  axioms for each. A trial run showed that `write_products` needs only `propext`, and this one line was corrected.

## Limits

- `leanchecker` runs Lean's own kernel on the exported proofs. It is a second check, not a second kernel.
- `leanchecker` accepts axioms. That is why the axiom list is checked separately.
- `replay.log` covers the main results, with everything they depend on. The other names in `axioms.log` were not replayed by name.
- The logs show that the Lean statements are proved. Whether the statements say what the text says must be
  judged by reading them.
- In the logs, the folder of the clone, the folder of Lean and the home folder are replaced by `<repo>`, `<lean>` and `<home>`. Nothing else was changed.

The logs of the experiment are in [`programs/practical-size/logs/2026-12-25-18eaa15`](../../../programs/practical-size/logs/2026-12-25-18eaa15).
