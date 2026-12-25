# Lean check

Lean 4.38.0-rc2 with Mathlib v4.38.0-rc2. Build with `lake exe cache get && lake build`, then
`lake env lean SuperGap/Axioms.lean`. With an existing Mathlib checkout, `MATHLIB=/path ./run.sh` compiles
the same files and stops at the first error. The 28 results listed in
`SuperGap/Axioms.lean`, with everything they depend on, were also exported with
`lake env leanexport SuperGap.Final -- <names>` and accepted by `leanchecker --from-export`.
There is no `sorry`, and only the standard axioms
`propext`, `Classical.choice` and `Quot.sound` are used.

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
[`notes/stacking.md`](../notes/stacking.md). Print their axioms with
`lake env lean SuperGap/SignedAxioms.lean`, `lake env lean SuperGap/ThresholdAxioms.lean`, `lake env lean SuperGap/SgnAxioms.lean` and `lake env lean SuperGap/StackAxioms.lean`.
The main results below were also accepted by `leanchecker --from-export`.

| Result | Lean | Covered |
|---|---|---|
| Theorem 3 (c) and Corollary 4 for any entry law, including ±1 (signed) codes | `lower_c_indep_g`, `lower_c_same_g`, `corollary4_signed` (`Signed.lean`) | yes |
| Threshold readout needs `m log2 m - 1` bits (Theorem A), for any capture rule and readout map | `thresholdA`, `thresholdA_bits` (`Threshold.lean`) | yes |
| The counting method cannot demand more than about `4 log2 d` bits per feature under threshold readout (Theorem B) | `thresholdB`, `tripleB_abstract`, `mode_exists` (`ThresholdB.lean`) | yes |
| A network of width `Θ(sqrt(m log m))` decodes correctly under threshold readout (Theorem C) | `decode_correct` (`ThresholdC.lean`), `E1_union`, `E3_union`, `E2_bound` (`ThresholdProb.lean`), `load_tail` (`ThresholdCLoad.lean`), `thresholdC_main` (`ThresholdCMain.lean`), `netC_yout`, `netC_mem_nets` (`ThresholdCNet.lean`) | yes: `thresholdC_limit` (`SignedLimit.lean`) states it as a limit, for density above `a log m` with any `a > 1` and up to `(log m)^2`; `sparse_fails` (`SharpNeg.lean`) shows failure for `a < 1` |
| **Theorem D**: at every density up to `(log m)^2`, a network of width `O(sqrt(m log m))` with `O(m log m)` bits succeeds with probability at least `(1-(1-p)^n)^m - o(1)`, and nothing can do better | `decodeD` (`SharpDecode.lean`), `Pr_*` (`SharpProb.lean`), `thresholdD_main` (`SharpMain.lean`), `netD_youtD`, `netD_mem_nets`, `zero_pattern_fails`, `Pr_no_zero` (`SharpNet.lean`), estimates (`SharpEst.lean`), `thresholdD_limit`, `thresholdD_upper` (`SharpLimit.lean`) | yes, including the limit. 0/1 codes only |
| **Theorem E (stacking)**: any number of layers can follow each other at width `O(sqrt(m log m))`, each step a block of depth 24 with `O(m log m)` bits, and the state after every step is read correctly | `rep_read`, `rep_out` (`StackSem.lean`), `net_append`, `Rz.par` (`StackPar.lean`), `block` (`StackBlock.lean`), `stacks_of_blocks`, `stacking` (`StackLimit.lean`) | yes, including the limit. 0/1 codes; the first input is given in the compact format. `stacking_sharp`, `stacking_upper` (`EdgeLimit.lean`, with `EdgeSem.lean`, `EdgeBlock.lean`) extend it to every density up to `(log m)^2`, with the exact success probability |
| **Theorem F**: ±1 output codes at every density up to `(log m)^2`: a depth-2 network of width `O(sqrt(m log m))` succeeds with probability at least `(1-(1-p/2)^n)^m - o(1)`, and no ReLU network does better | `read` (`SgnDet.lean`), `Pr_typ` (`SgnProb.lean`), `solv_of_typ` (`SgnNet.lean`), `sgn_sharp`, `sgn_upper` (`SgnLimit.lean`) | yes, including the limit |
| Theorem A for any column law and any capture rule; ±1 codes in particular | `thresholdA_gen`, `thresholdA_gen_bits`, `thresholdA_signed` (`SignedThreshold.lean`) | yes |
| Theorem C for ±1 output codes | `decodeS_correct` (`SignedThreshold.lean`), `meet_code_law`, `thresholdCS_main` (`SignedThresholdMain.lean`) | yes: `thresholdCS_limit` (`SignedLimit.lean`) states it as a limit, for density above `a log m` with any `a > 2` and up to `(log m)^2`. `thresholdCS_upper_net` and `sparseS_fails` (`SharpNeg.lean`) show that density below `a log m`, `a < 2`, fails for every ReLU network |
