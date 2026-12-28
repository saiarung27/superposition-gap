# Lean check

Lean 4.38.0-rc2 with Mathlib v4.38.0-rc2. Build with `lake exe cache get && lake build`, then
`lake env lean SuperGap/Axioms.lean`. With an existing Mathlib checkout, `MATHLIB=/path ./run.sh` compiles
the same files and stops at the first error. `./verify.sh` runs the whole check and writes logs. The 28 results listed in
`SuperGap/Axioms.lean`, with everything they depend on, were also exported with
`lake env leanexport SuperGap.Final -- <names>` and accepted by `leanchecker --from-export` ([log](logs/2026-12-25-18eaa15/replay.log)).
There is no `sorry`, and only the standard axioms
`propext`, `Classical.choice` and `Quot.sound` are used ([log](logs/2026-12-25-18eaa15/axioms.log)). [`CHECK.md`](CHECK.md) lists the logs for each theorem.

| Paper | Lean | Covered |
|---|---|---|
| Number of networks of size at most B | `card_nets` | yes, with `2^B` in place of `2^(B+1)` |
| Theorem 3 (a), (b), (c) | `lower_a`, `lower_b`, `lower_c_indep`, `lower_c_same` | yes; (a) and (b) as counts of codes |
| Equations (1), (2) | `matching`, `parity` | yes |
| Lemma 5 | `table`, `tableStage` | yes, with width |
| Lemma 6 | `exists_hash`, `dictStage`, `dictStage_width` | yes, with width; both hash levels use Toeplitz seeds |
| Lemma 7 | `separation_two`, `separation_le_one`, `sepStage` | yes, with width |
| Lemma 8 | `write_products` and the last layers of `designed_perm_core`, `designed_and_core` | parts (i) to (iii) of the code |
| Lemma 9 | `p1_fails`, `p2_fails` | yes; bounds `m^3 (2/q)^w` and `1/m^2` |
| Lemma 10 | `Setup.decoding`, `Setup.realize9` | yes |
| Theorem 1 | `theorem1_perm`, `theorem1_and` | yes, for the code with parts (i) to (iii); width at most `700 sqrt(m log2 m)` |
| Theorem 2 (a) | `upper`, `upper_block` | yes, for `m >= 16`, with depth 11, width `110 w q`, `m log2 m <= q^2 <= 4 m log2 m` |
| Theorem 2 (b) | `theorem2_and` | yes, with depth 27 and explicit width |
| Corollary 4 | `corollary4` | yes, for networks of any depth |

All network statements are about `Net` and bound the size by `12 n^2` bits per layer.
Not covered: part (iv) of the designed code and the remark that it can be read by a linear map, the
simplification of `m^3 (2/q)^w` to the form in the paper, and all statements about other papers.

## Extensions after the published version

These files are not part of the paper on Zenodo. The proofs are written out in
[`notes/threshold-readout.md`](../notes/threshold-readout.md) and
[`notes/threshold-upper-bound.md`](../notes/threshold-upper-bound.md),
[`notes/sign-borderline.md`](../notes/sign-borderline.md),
[`notes/sharp-threshold.md`](../notes/sharp-threshold.md) and
[`notes/stacking.md`](../notes/stacking.md),
[`notes/gates.md`](../notes/gates.md),
[`notes/depth.md`](../notes/depth.md),
[`notes/depth-gaps.md`](../notes/depth-gaps.md). Print their axioms with
`lake env lean SuperGap/SignedAxioms.lean`, `lake env lean SuperGap/ThresholdAxioms.lean`, `lake env lean SuperGap/SgnAxioms.lean`, `lake env lean SuperGap/GateAxioms.lean`, `lake env lean SuperGap/DepthAxioms.lean`, `lake env lean SuperGap/TypicalAxioms.lean` and `lake env lean SuperGap/StackAxioms.lean`.
`axioms.sh` runs all of these and compares the output with `expected-axioms.txt`.
`run.sh` prints the axioms of every main result. `replay.sh` exports the main results below and checks them again
with `leanchecker --from-export`. The full output of both, with the versions used, is in [`logs/2026-12-25-18eaa15`](logs/2026-12-25-18eaa15).

Theorems A to F are about permutations of the features, Theorem G about AND gates. C to G are about threshold readout, at most `v`
active features with `v` fixed, independent random input and output codes, and density at most `(log m)^2`. The
network may depend on the codes. "Large m" is astronomically large in the proofs of C to G.

| Result | Lean | Covered |
|---|---|---|
| Theorem 3 (c) and Corollary 4 for any entry law, including ±1 (signed) codes | `lower_c_indep_g`, `lower_c_same_g`, `corollary4_signed` (`Signed.lean`) | yes |
| Threshold readout needs `m log2 m - 1` bits (Theorem A), for any capture rule and readout map | `thresholdA`, `thresholdA_bits` (`Threshold.lean`) | yes |
| There are outputs `y_k` for which every `mu(T_k)` is at least `((tau-2)/d)^3 / (2(d+1))` (Theorem B). That the counting argument of Theorem A cannot demand more than about `4 log2 d` bits per feature follows from this in one line, on paper | `thresholdB`, `tripleB_abstract`, `mode_exists` (`ThresholdB.lean`) | yes |
| A network of width `Θ(sqrt(m log m))` decodes correctly under threshold readout (Theorem C) | `decode_correct` (`ThresholdC.lean`), `E1_union`, `E3_union`, `E2_bound` (`ThresholdProb.lean`), `load_tail` (`ThresholdCLoad.lean`), `thresholdC_main` (`ThresholdCMain.lean`), `netC_yout`, `netC_mem_nets` (`ThresholdCNet.lean`) | yes: `thresholdC_limit` (`SignedLimit.lean`) states it as a limit, for density above `a log m` with any `a > 1` and up to `(log m)^2`; `sparse_fails` (`SharpNeg.lean`) shows failure for `a < 1` and `p <= (1-a)/2` |
| **Theorem D**: at every density up to `(log m)^2`, a network of width `O(sqrt(m log m))` with `O(m log m)` bits succeeds with probability at least `(1-(1-p)^n)^m - o(1)`, and no output, from any network, is read correctly with higher probability | `decodeD` (`SharpDecode.lean`), `Pr_*` (`SharpProb.lean`), `thresholdD_main` (`SharpMain.lean`), `netD_youtD`, `netD_mem_nets`, `zero_pattern_fails`, `Pr_no_zero` (`SharpNet.lean`), estimates (`SharpEst.lean`), `thresholdD_limit`, `thresholdD_upper` (`SharpLimit.lean`) | yes, including the limit. 0/1 codes only |
| **Theorem E (stacking)**: any number of layers can follow each other at width `O(sqrt(m log m))`, each step a block of depth 24 with `O(m log m)` bits, and the state after every step is read correctly | `rep_read`, `rep_out` (`StackSem.lean`), `net_append`, `Rz.par` (`StackPar.lean`), `block` (`StackBlock.lean`), `stacks_of_blocks`, `stacking` (`StackLimit.lean`) | yes, including the limit. 0/1 codes; the first input is given in the compact format. `stacking_sharp`, `stacking_upper` (`EdgeLimit.lean`, with `EdgeSem.lean`, `EdgeBlock.lean`) extend it to every density up to `(log m)^2`, with success probability at least `(1-(1-p)^d)^m - o(1)`, where `d` is the code length, and at most `(1-(1-p)^d)^m` |
| **Theorem G (stacking AND gates)**: on the format of Theorem E, every layer of AND gates of fan-in at most `r` is a block of depth 24 and width `O(sqrt(m log m))`, and any number of such layers can follow each other as long as at most `v` features are active at every stage | `gblock` (`GateBlock.lean`), `gates_sharp`, `gates_upper` (`GateLimit.lean`) | yes, including the limit, at every density up to `(log m)^2`. 0/1 codes; the first input is given in the compact format; different outputs have different input lists |
| **Theorem F**: ±1 output codes at every density up to `(log m)^2`: a depth-2 network of width `O(sqrt(m log m))` succeeds with probability at least `(1-(1-p/2)^n)^m - o(1)`, and no ReLU network does better | `read` (`SgnDet.lean`), `Pr_typ` (`SgnProb.lean`), `solv_of_typ` (`SgnNet.lean`), `sgn_sharp`, `sgn_upper` (`SgnLimit.lean`); any network: `thresholdCS_upper_net` (`SharpNeg.lean`) | yes, including the limit. The input density `q` is chosen by the construction, `q n = 2 ceil(5(v+1) log m)` |
| Theorem A for any column law and any capture rule; ±1 codes in particular | `thresholdA_gen`, `thresholdA_gen_bits`, `thresholdA_signed` (`SignedThreshold.lean`) | yes |
| Theorem C for ±1 output codes | `decodeS_correct` (`SignedThreshold.lean`), `meet_code_law`, `thresholdCS_main` (`SignedThresholdMain.lean`) | yes: `thresholdCS_limit` (`SignedLimit.lean`) states it as a limit, for density above `a log m` with any `a > 2` and up to `(log m)^2`. `thresholdCS_upper_net` and `sparseS_fails` (`SharpNeg.lean`) show that density below `a log m`, `a < 2`, fails for every ReLU network if `p <= (2-a)/2` |
| **Theorem H (depth)**: two ReLU layers per stacked step are enough at width `O(sqrt(m log m))` with `O(m log m)` bits; one layer is not, for any format of the state, because some permutation fails | `mid_eq`, `st_eq`, `two_steps` (`DepthUpper.lean`), `stacking_two_layers`, `two_layers_suffice`, `least_depth_is_two` (`DepthMain.lean`); `one_layer_width` (`DepthLower.lean`), `one_layer_bits` (`DepthBits.lean`), `one_layer_fails`, `one_layer_width_limit` (`DepthLimit.lean`) | yes, including the limits. The two-layer state keeps the active features in slots. Exact format, same before and after a step. See [`notes/depth.md`](../notes/depth.md) |
| **Theorem I (typical permutations)**: for states with a bounded number of values per neuron, one layer at width `O(sqrt(m log m))` fails for almost all permutations, exact or noisy, for any real weights; changing formats allow at most `log m / log log m` steps in a row if every step works for at least a fixed fraction of permutations (one active feature, integer format, fixed range K, m>=120^10 for part (a); noise independent of the feature, strict distance <1/2) | `cut_inj`, `count_le` (`TypicalCount.lean`), `unit_bound`, `mass_step` (`TypicalStep.lean`), `fraction_le`, `most_permutations_fail`, `chain`, `changing_formats` (`TypicalMain.lean`) | yes, including the limits. Integer states in a window of width `K`. See [`notes/depth-gaps.md`](../notes/depth-gaps.md) |
| **Theorem J (AND gates in two layers)**: stacks of layers of AND gates with two network layers for each, at width `O(sqrt(m log m))` with `O(m log m)` bits | `mi_eq`, `sta_out`, `and_step` (`AndUpper.lean`), `out_spec`, `and_two_layers` (`AndMain.lean`) | yes, including the limits. At most `F` gates of a layer share their first input, `F` fixed. The state keeps the active features in slots. See [`notes/depth-gaps.md`](../notes/depth-gaps.md) |
| **Theorem K (one layer per step with a linear map after it)**: if a fixed linear map may follow the activation, one ReLU layer of `O(sqrt(m))` units per step applies almost every list of permutations in one format, and every list of fewer than `5m` permutations in a format chosen for the list; the same for layers of AND gates | `spread_prob` (`ResProb.lean`), `exists_T`, `hidden_step` (`ResNet.lean`), `good_stack`, `good_rel` (`ResMain.lean`), `one_hidden`, `one_hidden_perm`, `size_le` (`ResFinal.lean`), `good_ren`, `any_list`, `any_list_and` (`ResAny.lean`) | yes, for all `m`, with explicit constants. Weights up to about `m^(r+1)`; width in proportion to `F`. With a fourth ReLU per table, errors in the state of size up to `eps` (about `m^(-3/2)` for permutations) are removed completely at every step: `clean_step`, `clean_stack` (`ResNoise.lean`). The state keeps the active features in slots. See [`notes/one-hidden-layer.md`](../notes/one-hidden-layer.md) |
| **Theorem L (one format)**: in one format without slots, one ReLU layer of `O(sqrt(m) log m)` units and a fixed linear map per step do every sequence of permutations exactly, and every sequence of layers of two-input gates (AND, OR, XOR, a and not b, copy) | `exists_cert` (`OneCert.lean`), `exists_good_keys` (`OneProb.lean`), `perm_step`, `gate_step`, `outG_err` (`OneStep.lean`), `one_layer_per_step` (`OneMain.lean`) | yes, for all `m`, `v` and `F`, with explicit but huge constants. Fan-out at most `F`; gates give 0 on (0,0). See [`notes/one-format.md`](../notes/one-format.md) |
| **Theorem M (errors)**: in a rotated format one layer removes errors up to about `m^(-1/4)`; with a rounding layer, two layers per step remove errors up to 1/4 | `one_layer_rotated` (`OneDense.lean`), `two_layers_per_step` (`OneClean.lean`) | yes |
| **Theorem N (limit)**: one layer that computes every permutation and removes all errors of size `eps` completely needs `n >= eps^2 m / (28 log(2m))` units, for any real weights | `exists_core`, `output_eq` (`OneLimit.lean`), `exists_draws`, `card_linear`, `exact_removal_count`, `exact_removal_bound` (`OneBound.lean`) | yes. The map after the layer is the same for all permutations. Exact removal only |
