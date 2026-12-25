# Theorem F: ±1 output codes at every density up to (ln m)²

Status: in Lean, `sgn_sharp` in `formal/SuperGap/SgnLimit.lean` (what the network achieves) and
`thresholdCS_upper_net` in `SharpNeg.lean` (nothing does better). The text below is a guide to the Lean
proof. It gives every event and the idea of every bound; the arithmetic is in the Lean files. No
expert has reviewed it yet.

## Plain summary

In a random ±1 code each entry is 0, +1 or −1. A ReLU network has nonnegative outputs, so it can only
switch a feature on through its +1 entries. A feature without any +1 entry can never be read. Theorem F
says that this is the only obstacle, for every density L ≤ (ln m)²: a depth-2 network of width
O(√(m log m)) has a success probability within o(1) of the probability that every feature has a +1
entry. At low density that probability is itself close to 0, and then nothing works. Theorem C covered
only density above a·ln m with a > 2. The hard case is density close to 2 ln m, where some features
have a single +1 entry.

## Setting

- Task: m features, a fixed permutation π, at most v active features, v ≥ 1 fixed. Permutations only.
- Output code: m columns of length n with independent entries, 0, +1, −1 with probabilities 1 − p, p/2,
  p/2. L = pn. N_j is the number of nonzero entries of column j.
- Input code: independent of the output code, 0/1 entries, Bernoulli(q) with qn = 2K and
  K = ⌈5(v+1) ln m⌉. The construction chooses q. The input for the active set A is the sum of its
  columns.
- Threshold readout: feature j is read as active iff N_j ≥ 1 and 2⟨c_j, y⟩ ≥ N_j. The network does not
  write the code of π(A) exactly.
- The network may depend on both codes and on π.

## Theorem F

For every fixed v ≥ 1 there is C such that for every η > 0 and all m ≥ m₀(v, η) there are
n ≤ C√(m ln m) and q with the following property. For every p with pn ≤ (ln m)² and every
permutation π, with probability at least (1 − (1 − p/2)ⁿ)^m − η over the two codes, there is a ReLU
network of depth 2, with at most 4n neurons per layer and 122n² bits, such that for every active set A
with |A| ≤ v (the empty set included) the readout returns exactly π(A).

In the other direction, for every ReLU network, of any depth ≥ 1, width and size, and for any way of
feeding it the input code, the success probability is at most (1 − (1 − p/2)ⁿ)^m
(`thresholdCS_upper_net`; `sgn_upper` is the special case of the networks above). Reason: with
y ≥ 0, a column without a +1 entry has ⟨c_j, y⟩ ≤ 0.

## Outside the window

Write x = ln m.
- **L < 1.999x.** The bound (1 − (1 − p/2)ⁿ)^m increases with p, and at L = 1.999x it is about
  exp(−m^{0.0005}). So it is below η for large m and there is nothing to prove.
- **L > 2.001x.** Theorem C for ±1 codes with a = 2.001 (Lean: `limitS_dense`). It uses the same n and q,
  which are chosen before p, and its network is a special case of the one here (`solv_of_reads`).

## The window 1.999x ≤ L ≤ 2.001x

A column is **short** if it has fewer than τ = ⌈10⁻⁴x/v⌉ entries +1, else **long**. For a column with at
least one +1 entry, i_j is its first +1 position.

**The problem.** A short column j may have one +1 entry, at i_j. To be read it needs output at least N_j/2
there. About √m other columns, up to powers of ln m, also have a nonzero entry at i_j. Those with few
nonzero entries would be switched on by mistake.

**Bad columns** (Lean: `Bad`). Column l is bad if there is a short column j ≠ l with a nonzero entry of l
at i_j, and one of these holds:
- N_l ≤ z = ⌊1.14x⌋, or
- there is a second short column j₂ ≠ l, j with a nonzero entry of l at i_{j₂} ≠ i_j.

The second case is needed. If j and j₂ are both active, l gains twice, and a typical N_l would not
protect it.

**Three facts that make it work.**
1. A short column has only about half the usual number of nonzero entries: N_j ≤ 1.1x + 1, against about
   2x for a typical column. (Its +1 half is missing.)
2. So only columns with at most 1.14x nonzero entries are in danger from one short column. They are rare:
   about m^{0.3} of the √m columns that meet i_j. Columns that meet two short columns are rarer still.
3. A bad column has at least 0.15x entries −1. Writing the constant weight 4 on all of them lowers its
   overlap by more than the weight on i_j raises it. The positions of all bad columns together are few,
   about m^{0.35}·x of n ≥ √m, so every other column meets at most 9 of them.

**What the network writes** (Lean: `yF`, `Y`).
- Long target j: weight w = ⌈x/(1000v)⌉ on U_j, which is s = 40000v² of its +1 positions (the first s in
  a cyclic order, as in Theorem C). This needs τ ≥ s, which holds for large m.
- Short target j: weight B = ⌈0.56x⌉ on i_j, and weight 4 on the set R_j. R_j is the union of the −1
  positions of all bad columns that have +1 at i_j. A position in several of these columns gets 4, not
  more. If i_j itself lies in R_j it gets B + 4.
- The outputs of the active targets are added, except that a position lit by several long targets gets
  w only once.

**The conditions** (Lean: `Typ`).
- g0: every column has a +1 entry.
- gl, gu: 0.3x ≤ N_j ≤ 8x + 1 for all j.
- g3: short columns have N_j ≤ 1.1x + 1.
- g5: a short column has no nonzero entry at i_j of another short column j.
- g6: a column l ≠ j with a nonzero entry at i_j, j short, has at least m₁ = ⌈0.15x⌉ entries −1.
- g8: column l meets at most 9 positions of the columns that are bad even when l is ignored.
- g9: column j has at most 4 nonzero entries in U_k, k ≠ j.
- g10, g11: a column l that is bad because of j has no other nonzero position in common with j. This
  is why a short target is not hurt by its own R_j: a position of j in R_j would be a common position of
  j and such an l.

**Exact reading** (Lean: `read`). Let A be the target set and y the output.
- *Long target j.* Gain at least 2w(s − 4v). Losses: at most 2v(B + 4N_j) from short targets. The gain
  is about 80vx, N_j and the losses together are at most about 74vx.
- *Short target j.* Gain 2B ≥ 1.12x from i_j. Losses: at most 8vw + 72v ≤ 0.009x for large m. And
  N_j ≤ 1.1x + 1.
- *Wrong column l, not bad, long.* At most one short target j ∈ A has i_j in l, otherwise l would be bad.
  So 2⟨c_l, y⟩ ≤ 2B + 8vw + 72v ≤ 1.13x + O(1). If there is such a j, then N_l > z. If there is none, the
  term 2B is absent and N_l ≥ 0.3x suffices.
- *Wrong column l, bad.* For every j ∈ A with +1 of l at i_j, the set R_j contains all −1 entries of l.
  They contribute −4m₁ ≤ −0.6x, more than B. This holds for each such j separately, so any number of them
  is covered. The rest is at most 8vw + 72v < 0.3x ≤ N_l.
- *Wrong column l, short.* By g5 it has no entry at i_j of a short target. Its +1 entries number fewer
  than τ, so what R_j adds is at most 8τv, small against 0.3x.

**The conditions hold** (Lean: `Pr_typ`, `typ_terms`). Most rows are a union bound over at most three
columns, independence, and Chernoff bounds for the numbers of +1 and −1 entries (`col_bd`). The rows that
count bad or short columns use Markov's inequality. In g8 column l is left out when the bad columns are
determined, so that the two are independent. With P(short) ≤ e⁸·m^{−0.998}:

| Condition | Failure probability, up to constants and powers of ln m |
| --- | --- |
| gl, gu | m^{−0.1} |
| g3 | m^{−0.002} |
| g5 | m^{−0.49} |
| g6 | m^{−0.04} |
| g10, g11 | m^{−0.19} |
| At most m^{0.35} bad columns | m^{−0.04} |
| g8, given that | m^{−0.5} |
| g9 | m^{−0.5} |
| At most m^{0.01} short columns | m^{−0.008} |
| Loads: no position is chosen by 3Fs or more long targets, F = ⌊m/n⌋ + 1 | n·e^{−cFs}, some c > 0 |
| Input: every input column has between K and 4K ones | m^{−0.5} |
| Input: no false lit position in either memory | m^{−1} |

g0 fails with probability exactly 1 − (1 − (1 − p/2)ⁿ)^m. All the others tend to 0. Since
P(success) ≥ 1 − P(g0 fails) − P(another condition fails), this gives the theorem.

**The network** (Lean: `solv_of_typ`).
- The first layer holds two associative memories with threshold θ = K, each as in Theorem C: a 0/1 matrix
  and a pair of ReLUs per unit, relu(a − θ + 1) − relu(a − θ), so that a unit gives exactly 0 or 1. That is
  2n neurons for each memory.
- The first memory lights ∪ U_j over the long targets. The second has one unit for each feature whose
  target is short; there are at most m^{0.01} ≤ n of them.
- The second layer writes w on the units of the first memory and the stored vector (B on i_j, 4 on R_j)
  for each unit of the second.
- Bits: all but 6n + 2n·m^{0.01} entries are 0, 1 or −1 and cost at most 3 bits. The others cost O(log n)
  bits. For large m the total is at most 122n² in the bit count of the Lean files (`Net.size`). ∎

## What this does and does not cover

- Any fixed v, all densities L ≤ (ln m)², one step. Denser codes are not covered.
- Permutations under threshold readout. Not covered: ANDs, exact writing (where ±1 codes do not reach
  this width, `corollary4_signed`), and stacking ±1 codes.
- Independent Bernoulli input and output codes, with the input density above. The same code for
  input and output is not covered.
- The statement is for each π separately: with high probability over the codes there is a network for π.
- Networks whose last layer may be negative could use the −1 entries. They are not treated.
- The constants are very large. The Lean proof uses n ≈ 10⁶·√(m ln m) already for v = 1 and needs
  ln m ≥ 10⁹v³. So this is a statement about m → ∞ only. For real sizes see
  [`programs/practical-size`](../programs/practical-size).
