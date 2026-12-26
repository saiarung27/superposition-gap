# Record of the check

Every row points to the logs behind it. The names are in the namespace `SuperGap`. The versions, the way to repeat the
check and its limits are in [`logs/2026-12-25-18eaa15/README.md`](logs/2026-12-25-18eaa15/README.md).

| Result | Lean names | Commit | Build | Axioms | Replay | Date |
|---|---|---|---|---|---|---|
| Paper | the 28 results in `SuperGap/Axioms.lean` | 18eaa15 | [log](logs/2026-12-25-18eaa15/build.log) | [log](logs/2026-12-25-18eaa15/axioms.log) | [log](logs/2026-12-25-18eaa15/replay.log) | 2026-12-25 |
| Theorem 3 (c), Corollary 4 for ±1 codes | `corollary4_signed` | 18eaa15 | [log](logs/2026-12-25-18eaa15/build.log) | [log](logs/2026-12-25-18eaa15/axioms.log) | [log](logs/2026-12-25-18eaa15/replay.log) | 2026-12-25 |
| Theorem A | `thresholdA_bits`, `thresholdA_gen_bits` | 18eaa15 | [log](logs/2026-12-25-18eaa15/build.log) | [log](logs/2026-12-25-18eaa15/axioms.log) | [log](logs/2026-12-25-18eaa15/replay.log) | 2026-12-25 |
| Theorem B | `thresholdB` | 18eaa15 | [log](logs/2026-12-25-18eaa15/build.log) | [log](logs/2026-12-25-18eaa15/axioms.log) | [log](logs/2026-12-25-18eaa15/replay.log) | 2026-12-25 |
| Theorem C | `thresholdC_limit`, `thresholdCS_limit`, `sparse_fails`, `sparseS_fails` | 18eaa15 | [log](logs/2026-12-25-18eaa15/build.log) | [log](logs/2026-12-25-18eaa15/axioms.log) | [log](logs/2026-12-25-18eaa15/replay.log) | 2026-12-25 |
| Theorem D | `thresholdD_limit`, `thresholdD_upper` | 18eaa15 | [log](logs/2026-12-25-18eaa15/build.log) | [log](logs/2026-12-25-18eaa15/axioms.log) | [log](logs/2026-12-25-18eaa15/replay.log) | 2026-12-25 |
| Theorem E | `stacking`, `Edge.stacking_sharp`, `Edge.stacking_upper` | 18eaa15 | [log](logs/2026-12-25-18eaa15/build.log) | [log](logs/2026-12-25-18eaa15/axioms.log) | [log](logs/2026-12-25-18eaa15/replay.log) | 2026-12-25 |
| Theorem F | `Sgn.sgn_sharp`, `Sgn.sgn_upper`, `thresholdCS_upper_net` | 18eaa15 | [log](logs/2026-12-25-18eaa15/build.log) | [log](logs/2026-12-25-18eaa15/axioms.log) | [log](logs/2026-12-25-18eaa15/replay.log) | 2026-12-25 |
| Theorem G | `Edge.gates_sharp`, `Edge.gates_upper` | 18eaa15 | [log](logs/2026-12-25-18eaa15/build.log) | [log](logs/2026-12-25-18eaa15/axioms.log) | [log](logs/2026-12-25-18eaa15/replay.log) | 2026-12-25 |
| Theorem H | `Depth.one_layer_width`, `Depth.one_layer_width_limit`, `Depth.one_layer_bits`, `Depth.one_layer_fails`, `Depth.two_steps`, `Depth.stacking_two_layers`, `Depth.two_layers_suffice`, `Depth.least_depth_is_two` | 18eaa15 | [log](logs/2026-12-25-18eaa15/build.log) | [log](logs/2026-12-25-18eaa15/axioms.log) | [log](logs/2026-12-25-18eaa15/replay.log) | 2026-12-25 |

In short: the build and [`run.sh`](logs/2026-12-25-18eaa15/run-sh.log) end with exit code 0, no axiom other than `propext`, `Classical.choice` and
`Quot.sound` occurs, and `leanchecker` accepts all the results in the table.

To repeat all of it: `./verify.sh` in this folder (about 40 minutes on two cores).

This shows that the Lean statements are proved. It does not show that they say what a reader expects. For
that, compare them with the statements in `notes/`.
