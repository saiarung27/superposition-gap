# Theorem G: layers of AND gates can be stacked at width √(m log m)

Status: in Lean (`gates_sharp`, `gates_upper` in `formal/SuperGap/GateLimit.lean`). The text below is a guide to
the Lean proof. No expert has reviewed it yet.

## Plain summary

Theorem E stacks layers that only move features around. Theorem G does the same for layers that compute: each
output feature can be the AND of a few input features. The code is random, the width is still
O(√(m log m)), and nothing goes wrong as the number of layers grows, as long as only a few features are active at
every stage.

The idea is short. In Theorem E the network lists the lit positions and looks up each active feature by its
own positions. For an AND gate it looks up the positions of all its inputs together. They are all lit exactly
when all inputs are active.

## Setting

- The random 0/1 code c, the readout and the compact format rep(A) are those of Theorem E
  ([`stacking.md`](stacking.md)), at every density pd ≤ (ln m)².
- v ≥ 1 and r ≥ 1 are fixed.
- A **layer** L has a set of output features (any subset of the m features). Output j has a list of r input
  features, S_j. Repetitions are allowed, so a list (a, a) copies the feature a. Different outputs have
  different lists.
- gate_L(A) is the set of outputs j with all of S_j in A.

## Theorem G

For all v, r ≥ 1 there are C and s such that for every η > 0 and all large m there is n ≤ C√(m log₂ m) with the
following property. For every d with m ≤ d² ≤ 8m·log₂ m and every p with pd ≤ (ln m)², with probability at least
(1 − (1 − p)^d)^m − η over c:

1. For every A with |A| ≤ v, the readout of c applied to rep(A) returns exactly A.
2. For every layer L there is a ReLU network of depth 24, width n and at most 288n² bits that maps rep(A) to
   rep(gate_L(A)) for every A with |A| ≤ v, with input and output on the same neurons.
3. For every list of layers, of any length k, one network of depth 24k and at most 288n²·k bits applies them one
   after the other. Its output is read correctly for every A for which at most v features are active at the
   start and after each layer.

The random event concerns c only. On it the statement holds for all layers and all lists at once.
(1 − (1 − p)^d)^m is the probability that no pattern is all zeros, and nothing does better (`gates_upper`,
`thresholdD_upper`).

## Proof

The block is that of Theorem E with two changes (`gblock`).

- **Keys.** The key of output j is the list of the r·s positions of its inputs, in order (`KE`). By the
  property `Good.key` of the format, all positions of a feature are lit only if the feature is active. So all
  positions in the key of j are lit exactly when S_j ⊆ A.
- **One hit per active gate** (`ghit_count`, `ghit_uniq`). For each map τ from the r·s places of a key to
  the at most vs places in the list of lit positions, the network looks up the key read off at τ. An active
  gate is found by exactly one τ. A given τ finds at most one gate, since different outputs have different input
  lists and different features have different position lists.

The number of maps τ is at most (vs)^{rs}, a constant. The table has at most m keys of O(log m) bits. The rest is
as before: the values are the positions of the output feature, written with weight w. The code, its
probability and the format do not change, so the probability bound is that of `stacking_sharp`. ∎

## What this does and does not cover

- 2-ANDs are the case r = 2. A layer can mix ANDs and copies. So any circuit of AND gates can be run in
  superposition, layer by layer, if at most v features are active at every stage.
- One block computes gate_L(A) for all |A| ≤ v even if gate_L(A) has more than v elements. Only the reading and
  the next layer need |gate_L(A)| ≤ v. For v active features and r = 2 there can be up to about v² active
  outputs.
- There is no NOT and no OR. General Boolean layers are not covered.
- The lower bound: for m ANDs of distinct pairs, the counting bound of Adler and Shavit gives Ω(m log m) bits. So
  the width is optimal up to a constant at constant depth with O(1) bits per parameter on average.
- 0/1 codes only. The first layer gets its input in the compact format. The constants are far larger than those
  of Theorem E.

## Relation to earlier work

Theorem 1 of the published paper computes pairwise ANDs at this width with a code designed for the purpose, for at
most two active features. Adler and Shavit (arXiv:2409.15318) compute ANDs with random codes, write the output code
exactly, and need O(√m·log m). Hänni, Mendel, Vaintrob and Chan (arXiv:2408.05451) stack approximate AND layers with
error correction at larger width. See also the works listed in [`stacking.md`](stacking.md).
