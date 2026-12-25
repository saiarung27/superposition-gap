# Theorem E: permutation layers can be stacked at width √(m log m)

Status: in Lean (`stacking` in `formal/SuperGap/StackLimit.lean`). The text below is a guide to the Lean
proof: the idea of every step is here, but the exact constants (24 layers, 288n² bits, weights at most 4)
are proved only in the Lean files. No expert has reviewed it yet.

## Plain summary

Theorem C writes an answer by lighting only a few positions of the right pattern. The readout
accepts that. But the next layer expects an input it can use, and a few lit positions is not the
full pattern. So it was open whether such layers can follow each other at the small width.

They can, for permutations and with a compact format for the state between layers. The next layer does not need the full pattern. It lists the lit positions, works out from
them which features are active, looks up the image of each one in a table, and lights the positions
of the images. Input and output have the same format, so any number of layers can follow each other.
The width stays Θ(√(m log m)), and the state after every layer is read correctly.

## Setting

- One random 0/1 output code c on [m] with d positions, entries Bernoulli(p), L = pd.
- m ≤ d² ≤ 8·m·log₂ m. At most v active features, v ≥ 1 fixed.
- Threshold readout of Adler and Shavit (`thr`): feature j is read as active iff c_j has at least
  one 1 and 2⟨c_j, y⟩ ≥ |c_j|.

**Compact format.** Feature j gets s fixed positions U_j inside its own pattern (the first s ones
of c_j). An active set A is represented by rep(A) = w·Σ_{j∈A} 1_{U_j}. This is again a sum of one
fixed vector per active feature.

## Theorem E (Lean: `stacking`)

For every v ≥ 1 and a > 1 there are constants C and s such that for every η > 0 and all large m
(how large depends on v, a and η) there is a width n ≤ C√(m log₂ m) with the following property. For every d as above and every p with
a·ln m ≤ pd ≤ (ln m)², with probability at least 1 − η over c:

1. For every A with |A| ≤ v, the readout of c applied to rep(A) returns exactly A.
2. Every permutation π of [m] has a ReLU network of depth 24, width n and at most 288n² bits that
   maps rep(A) to rep(π(A)) for every A with |A| ≤ v, with input and output on the same neurons.
3. For every list of permutations, of any length k, one network of depth 24k and at most 288n²·k
   bits applies them one after the other, and its output is read correctly.

The random event concerns c only. On it, the statement holds for all permutations at once, and
there is no error that grows with the number of layers.

## Proof

**What is needed of c** (`Compact`). Let r = 4.
- every pattern has at least ℓ = ⌈εL⌉ and at most u = ⌊4L⌋ ones;
- for j ≠ k, pattern j has at most r ones in U_k;
- s = ⌈32v/ε⌉ and w = ⌈εL/(16v)⌉, so that s ≤ ℓ, u ≤ 2sw, 2vrw < ℓ and vr < s for large m.

**These hold with probability tending to 1** (`Pr_compact`). Choose ε in (0,1) with
g = a(1 − ε + ε ln ε) > 1. This is possible because the bracket tends to 1 as ε → 0.
- P(some pattern has fewer than ℓ ones) ≤ (1/ε)·m^{1−g} (`est_lo`).
- P(some pattern has more than u ones) ≤ m^{−1} (`est_hi`).
- For fixed j ≠ k, U_k is independent of c_j, so P(c_j has at least 5 ones in U_k) ≤ C(s,5)·p⁵. The
  sum over pairs is at most m²·(sL/d)⁵ ≤ s⁵(ln m)^{10}·m^{−1/2}, since d ≥ √m (`est_pairs`).

**Reading** (`rep_read`). If j ∈ A then ⟨c_j, rep(A)⟩ ≥ ws, and 2ws ≥ u ≥ |c_j|. If j ∉ A then
⟨c_j, rep(A)⟩ ≤ w·v·r, and 2wvr < ℓ ≤ |c_j|.

**Finding the active features** (`lit_key`, `hit_iff`, `hit_count`). Let lit(A) be the set of
nonzero positions of rep(A), so lit(A) = ∪_{j∈A} U_j. If U_j ⊆ lit(A) then j ∈ A: otherwise
s = |U_j| ≤ Σ_{k∈A} |c_j ∩ U_k| ≤ vr < s. So the active features are exactly those with all s
positions lit. lit(A) has at most T = vs elements. Number them in increasing order. An active
feature j then corresponds to exactly one injective map τ from its s positions to places in
the list: τ(σ) is the place of the σ-th position of U_j. The order matters. The key of j is the list
of its s positions in a fixed order, so the same places in another order give another key and are not
counted again. A given τ belongs to at most one active feature, because two features with the same list
would share s > r positions (`E_inj`, `hit_uniq`).

**The network** (`block`), with T, s, v constant and N = Θ(√(m log m)):
- *Layers 1–5* (`frontStage`): compute the bit [i ∈ lit(A)] as relu(y) − relu(y − 1), the rank of i
  in the list by prefix sums, the bits "i is number t", and from them the binary address of the
  t-th lit position. They also compute the bit "there is a t-th lit position" (`hasPos`).
- *Layers 6–20* (`lookupStage`): for each τ (a constant number), join the s addresses into one key of
  O(log m) bits and look it up in the dictionary with the m keys "positions of U_j" and values
  "positions of U_{π(j)}". This is the dictionary of the published paper (Lemma 6, `dictStage`). A
  key that is not in the table returns 0. A lookup counts only if all its places exist (`hasPos`), so an
  unused place cannot be mistaken for position 0.
- *Layer 21* (`Rz.par`): collect the parallel lookups.
- *Layers 22–24*: turn each address into the position it names, with weight w (using w copies of
  the two halves of the address), and add. The result is rep(π(A)) (`rep_out`).

All weights are at most 4 in absolute value and all biases at most n. The width is a constant times
N (`block_exists`).

**Stacking** (`net_append`, `stacks_of_blocks`). The blocks have the same format and the same neurons
on both sides, so they can be composed. |π(A)| = |A|, so the bound v holds after every layer. ∎

## At every density up to (ln m)² (Lean: `stacking_sharp`, `stacking_upper`)

Same setting: d with m ≤ d² ≤ 8m·log₂ m, blocks of depth 24 with at most 288n² bits, and one event on c for
all permutations at once. Now p can be anything with pd ≤ (ln m)². Near density ln m some patterns have only
a few ones. The success probability is at least (1 − (1 − p)^d)^m − η for all large m, uniformly in p.
(1 − (1 − p)^d)^m is the probability that no pattern is all zeros. No readable state exists otherwise, so
nothing does better. `stacking_upper` states this for the format used here, and `thresholdD_upper` for any
output whatsoever.

For pd < 0.9 ln m this probability tends to 0 and there is nothing to prove. For pd ≥ 0.9 ln m the changes are:
- Feature j gets min(s, |c_j|) positions instead of s, all with the same weight w. For a short pattern that
  is every one it has (at least one), and w ≥ 1 is more than the readout needs.
- Positions of short patterns (fewer than L/100 ones) are reserved, as in Theorem D: long patterns choose
  their positions elsewhere. Supports of different short patterns are disjoint, with probability tending
  to 1 (this uses pd ≥ 0.9 ln m).
- A short pattern has nothing lit in it unless it is active. So the readout is right, and one lit position
  of a short pattern already shows that it is active.
- The keys of the table are lists of s positions with repetitions, and a repeated position is written
  only once.

## Is the width optimal?

Theorem A says that one layer under threshold readout needs at least m·log₂ m − 1 bits, whatever the
input format is, provided it does not depend on the output code. In a stack the input and output
format come from the same code c, so that theorem does not apply as stated. The older counting
bound does: for fixed c, the m! permutations need different networks, so most of them need
log₂(m!) − 1 = Ω(m log m) bits and width Ω(√(m log m)) at constant depth.

## What this does and does not cover

- Any fixed v, density up to (ln m)². `stacking` needs density above a·ln m, a > 1. `stacking_sharp`
  (`EdgeLimit.lean`) removes this condition, see above. Denser codes and ±1 codes are not covered.
- The layers are permutations. The task can be different in every layer. A product of permutations is
  again a permutation, so part 3 alone could also be met by one block. The content is in part 2: the
  output of a block is in the format, and on the neurons, that the next block reads, and the state
  after each block is read correctly. Layers that compute ANDs are the subject of Theorem G (`gates.md`).
- The first layer receives its input in the compact format, which is a fixed linear encoding of
  the features. Starting from an unrelated random input code is not part of the Lean statement.
- A block has 24 ReLU layers, not one. Theorem H (`depth.md`) shows that two ReLU layers per step are enough
  with a slightly richer state, and that one is not.
- The constants are very large (they contain the number of injective maps from s to vs places). The
  theorem is about the growth in m.
- The active features are recovered explicitly inside each block, on a few neurons. So this shows what
  is possible, not how trained networks do it.

## Relation to earlier work

Hänni, Mendel, Vaintrob and Chan (arXiv:2408.05451) stack layers that compute in superposition, with
approximate computation and error-correction layers, at larger width. Adler and Shavit
(arXiv:2409.15318) write their code exactly, so their layers can be stacked at width O(√m·log m).
Linsefors and Bushnaq ("Circuits in Superposition 2", LessWrong, June 2025) embed many small circuits in
one large network, with noise bounds over several layers. Gibson ("Ping pong computation in superposition",
LessWrong, December 2025) gives a construction with zero error for exactly one active circuit at a time and a
designed layout of memory blocks: T = D²/d² circuits of width d at width about D. So stacking without error
is not new as such. What is different here: a random code read by a threshold, up to v active features,
and a bound on the bits. Theorem H.5 of "The Ball and the Box" (arXiv:2610.11744) composes threshold circuits
with Gaussian codes; it bounds the dimension and does not count neurons or bits.
I found no earlier statement at width O(√(m log m)) for a random code. That is the result of a
search, not a proof that none exists.
