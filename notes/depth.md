# Theorem H: the least depth of a stacked step is two

Status: in Lean (`formal/SuperGap/Depth*.lean`, main statement `least_depth_is_two` in `DepthMain.lean`). Axioms: propext,
Classical.choice, Quot.sound. No expert has reviewed it yet. This answers the question left open in `stacking.md`, whether one or
two ReLU layers per step are enough, in the sense stated here.

## Plain summary

Theorem E stacks steps at width O(√(m log m)) with 24 ReLU layers per step. Two layers are enough. One layer is not: whatever
fixed integer format is used to store the features, some permutation cannot be done in one layer at that width with O(1) bits per parameter.

**Read this with Theorem K** ([`one-hidden-layer.md`](one-hidden-layer.md)). "Two layers per step" holds only if the features must be back in the fixed format directly after the activation of every step.
If a fixed linear map may follow the activation, as in a transformer block, one ReLU layer per step is enough for almost all permutations, and a stack of T steps is an ordinary network with T layers.

## Setting

- m features, n neurons per layer. A *format* is an injective map φ from features to states in ℝⁿ: φ(j) is the state when only j is
  active. A *step* for a map f of the features takes φ(j) to φ(f(j)), for every j, in the same format on the same neurons.
- A layer is x ↦ relu(Wx + b). Bits are counted as in the paper (`Net.size`).

## Statements

**(a) Two layers suffice** (`two_layers_suffice`, `stacking_two_layers`). For fixed v there is a constant C such that for all m ≥ 2
there is a width n ≤ C√(m log₂ m) and a format for up to v active features on which every map f of the features is a network of
depth 2 with weights at most 4, biases at most n and at most 24n² bits. Any list of maps can be applied one after the other, with
two layers per map and no error. In the setting of Theorem E (same random code c, same densities, same range of d), with
probability at least 1 − η over c, a fixed linear map of the state is read correctly by Adler and Shavit's threshold rule for c
after every number of steps. Here C = 28v(s+2) + 24, with s from Theorem E.

**(b) One layer needs more** (`one_layer_width`, `one_layer_width_limit`). Let 16n ≤ m. If every permutation has a one-layer step on φ then

  m · ln(m/(2n)) < n².

The weights may be any real numbers and each unit may use any monotone activation. So n > ½√(m ln m) for all large m.

**(c) One layer with few bits needs more still** (`one_layer_bits`, `one_layer_fails`). Let the states φ(j) and the weights be integers and the network have at most Bn²
bits, B ≥ 1, and λ = log₂(m/n) ≥ 4eB. Then

  3 m λ ln(m/(2n)) < 32 B n² ln(λ/(4B)).

For fixed B and large m this gives n² ≥ c·m(log m)²/(B log log m) with an absolute c > 0 (this rewriting is on paper only; the inequality above and the next
sentence are in Lean). For all constants C, B and all large m, no format on n ≤ C√(m log₂ m) neurons lets every
permutation be done by one layer with at most Bn² bits.

(a) and (c) together: at width Θ(√(m log m)) with O(1) bits per parameter the least depth is exactly 2 (`least_depth_is_two`).

## Proof of (a)

*Format.* Write j = q·α + β with β < q and α < D, where D = ⌈√(8m log₂ m)⌉ and q = ⌊m/D⌋ + 1. A slot that holds j has one lit neuron
for α and one for β, and, for each of the s positions of the compact format of j, one lit neuron for that position. An empty slot has
none. There are v slots, each with s + 2 digits below D ≤ 2^l, so v(s+2)D neurons.

*Layer 1.* For every slot, every digit t, every β' < q and every bit number o < l there is a neuron

  relu( Σ_α T(o, t, α, β')·x_α + x'_β' − 1 ),

where T(o, t, α, β') is bit o of digit t of f(qα + β'). It is 1 exactly if β = β' and that bit is 1. One more "bit" is always 1; it
shows that the slot is not empty. This takes v(s+2)(l+1)q = O(√(m log m)) neurons (`mid_eq`).

*Layer 2.* The neuron for value k of digit t adds the bits o that are 1 in k, subtracts those that are 0 in k (summed over β'), and subtracts
(number of ones of k, with the extra one) − 1. If the digit is z, the sum of the first two parts is at most the number of ones of k, with equality
only if z = k, since every bit in which z and k differ lowers it by one. So the neuron is 1 if z = k and 0 otherwise. In an empty slot the sum is 0,
the number of ones is at least 1, and the neuron is 0 (`compare`, `st_eq`).

*Reading.* Add the position neurons over the slots and the s digits and multiply by w. The result is the vector rep(A) of Theorem E, so
`rep_read` applies (`display`). ∎

## Proof of (b)

**1. Separation** (`level_sep`). Fix a unit i and a real c, and let T = {j : φ_i(j) > c}, u = |T|. Let X be any set of u features. Choose a permutation
π with π(X) = T. In the step for π, unit i outputs σ(w·φ(j) + b) = φ_i(π(j)), which is > c for j ∈ X and ≤ c for j ∉ X. As σ is monotone,
w·φ(j) > w·φ(k) for all j ∈ X, k ∉ X. So *every* set of u features can be cut off strictly by a linear form. Call such u separable. If u is separable, so is
m − u.

**2. Radon** (`radon_false`). Let Y be a set of features whose points φ(y) are affinely dependent, with |Y| ≤ 2u + 1 and u + |Y| ≤ m. Then u is not separable. By
Radon's theorem Y splits into P and Q whose convex hulls meet. The smaller part, say P, has at most u members. Extend it to a set X of u
features that avoids Q. A linear form that is larger on all of X than on all of Q cannot exist, because it takes one value at the common point.

**3. Centres** (`dichotomy`, `center`). Any n + 2 points in ℝⁿ are affinely dependent, so a separable u has 2u < n + 2 or 2(m − u) < n + 2. For a
unit i, lower c through the values of φ_i. The size of {φ_i > c} starts below (n+2)/2, and where it first leaves that range it must exceed
m − (n+2)/2. So there is a value c_i with fewer than (n+2)/2 features above it and fewer than (n+2)/2 below it, and both of these numbers are separable.

**4. Supports.** Let supp(j) = {i : φ_i(j) ≠ c_i} and S = Σ_j |supp(j)|, the sum over i of the two numbers of step 3. As φ is injective, at
most one support is empty, so S ≥ m − 1. Let u be the largest of all these numbers. Then u is separable, 2u ≤ n + 1 and S ≤ 2nu.

**5. Few supports in a small set** (`few_in`). Let W be a set of 2u − 2 units. If 2u features had their support in W, their points would agree with c
outside W, so they would lie in an affine space of dimension 2u − 2 and be dependent, against step 2. So at most 2u − 1 supports lie in W.

**6. Counting** (`few_small`, `core`). Let a = ⌊2S/m⌋ ≥ 1. More than m/2 features have |supp(j)| ≤ a, since the others contribute more than 2S/m each. Count
pairs (j, W) with |W| = w = 2u − 2 and supp(j) ⊆ W, using C(n,w)C(w,a) = C(n,a)C(n−a,w−a). This gives (m/2)·C(w,a) < (w+1)·C(n,a), hence

  m (2u − 1 − a)^a < 2(2u − 1) n^a.

From a·m ≤ 2S ≤ 4nu and m ≥ 16n we get 2u − 1 − a ≥ (3/8)·am/n. With 2u − 1 ≤ n,

  **m/(2n) < ( (8/3)·(n²/m) / a )^a.**  (∗)

**7. End.** For A > 0, (A/a)^a ≤ e^{A/e}. With A = (8/3)n²/m and 8/3 < e the right side of (∗) is at most e^{n²/m}. Take logarithms. ∎

## Proof of (c)

Row i of the weights determines the set π⁻¹(T_i), where T_i is the larger of the two sets of unit i, of size d_i. Over all permutations this set is equally
often each of the C(m, d_i) sets, and at most 2^k rows have at most k bits. So at least half of the permutations need at least
L_i = ⌊log₂ C(m, d_i)⌋ bits in row i, and the average is at least L_i/2 (`row_avg`). Summing over i, Σ L_i ≤ 2Bn². As C(m,d) ≥ (m/n)^d and λ ≥ 4,
L_i ≥ ¾ d_i λ. With S ≤ 2Σ d_i this gives λS ≤ (16/3)Bn², so a ≤ 4BA/λ, with A = (8/3)n²/m. For x ≤ A/e the function x ln(A/x) increases, and
4B/λ ≤ 1/e, so (∗) gives ln(m/(2n)) < (4BA/λ) ln(λ/(4B)), which is the claim. If n ≤ C√(m log₂ m) then λ ≥ ¼ log₂ m for large m, the left
side is of order m λ² and the right side at most of order m λ ln λ, a contradiction. ∎

## What this does and does not say

- (b) and (c) say that *some* permutation fails, for every format. Theorem I ([`depth-gaps.md`](depth-gaps.md)) shows that almost all permutations fail if every neuron
  takes a bounded number of values.
- The state must come back in the same format, exactly. Theorem I also covers noise, and formats that change from step to step.
- The state is the vector of neurons after the ReLU (or another monotone activation). A step W₂·relu(W₁x + b), with a free linear map after the ReLU and no second
  ReLU, is not covered by (b) and (c), and it is stronger: Theorem K ([`one-hidden-layer.md`](one-hidden-layer.md)) shows that it does almost every permutation at width O(√m).
- (c) limits the bits of the weights. Theorem I needs no such limit if every neuron takes a bounded number of values. For neurons with unlimited precision only (b) is known.
- The state in (a) lists the active features in slots and holds their addresses. It depends on the order of the slots, not only on the set of active features as in
  Theorem E, and it is a lookup table, not a description of what trained networks do.
- (a) is about maps of features (copies). Theorem J ([`depth-gaps.md`](depth-gaps.md)) does ANDs in two layers.

## Experiments (`programs/depth`)

- `two_layer.py` builds the two weight matrices of (a) with address digits only and runs 10 random permutations in a row, for m up to 2²⁰ and v up to 3. No
  state error in any run. The widest layer for m = 2²⁰, v = 1 has 5,028 neurons.
- `onelayer.c`, `sweep.py`: the most direct one-layer step with a random 0/1 code. For m = 2²⁰, v = 1 and at most 1% wrong runs it needs 34,463 units,
  each made of two ReLUs.

## Relation to earlier work

Lookup tables of N entries with about √N neurons and two hidden layers are known (for example Yun, Sra and Jadbabaie, NeurIPS 2019). Radon's theorem as a limit for
halfspaces is standard. arXiv:2610.28587 (October 2026) shows that every ReLU network can be simulated exactly with two hidden layers, but without a useful bound on the width, and it does not treat
stacked steps or a fixed format; here the point is the width. Baum (1988) bounds one-hidden-layer networks that compute arbitrary functions. What is used here in addition is that the state must return in the
same format; steps 3 to 6 rest on this. Adler and Shavit (arXiv:2409.15318) name the residual noise as the obstruction below √m·log m, without a separate proof. (c) gives a bound of
order √m·log m/√(log log m) for one layer. I found no earlier statement of (b), (c) or of the exact depth. That is the result of a search, not a proof that none exists.
