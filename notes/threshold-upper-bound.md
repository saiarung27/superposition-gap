# Theorem C: width √(m log m) suffices under threshold readout

Status:
- The proof below is complete on paper.
- Lean (`ThresholdC.lean`, `ThresholdProb.lean`, `ThresholdCLoad.lean`, `ThresholdCMain.lean`,
  `ThresholdCNet.lean`) proves `thresholdC_main`: for Bernoulli input and output codes, the
  probability that the actual ReLU network decodes some active set wrongly is at most the sum of
  the five error terms below.
- It also proves that this network is a `Net` of the same model as Theorem A, with
  O(n² + n log M) bits.
- The kernel replay (leanchecker) accepts it; it uses only propext, Classical.choice and
  Quot.sound; there is no sorry.
- `thresholdC_limit` (`SignedLimit.lean`) proves the limit: the failure probability tends to 0 for
  every density between a·ln m (a > 1) and (ln m)². `sparse_fails` (`SharpNeg.lean`) proves that
  below a·ln m with a < 1 everything fails. Nothing in Theorem C is left on paper only.
- The Lean limit uses the explicit constants listed in `sharp-threshold.md`.

## Plain summary

Adler and Shavit's network for Neural Permutation writes the whole output pattern, all
L ≈ log m ones of it, exactly. For random codes this costs an extra √(log m) in width (Theorem 3(c) and
Corollary 4 of the paper).

Under threshold readout the decoder only asks that the output overlap the right pattern in at
least half its ones and every other pattern in less than half. So the network only has to
light up a constant number s of positions of the right pattern, each with weight about L/(2s).
A Willshaw associative memory (a 0/1 matrix plus a threshold) stores "feature k → those s
positions" for all m features in about m·log m binary weights. That is width about √(m log m),
which matches Theorem A up to a constant factor.

## Terms

- Willshaw associative memory: a 0/1 matrix W with W[j][i] = 1 whenever some stored pair has
  input position i and output position j; an output unit fires when enough active input
  positions connect to it.
- Active set A: the set of input features that are on (at most v of them).
- Share: the number of lit output positions that fall inside a given pattern.
- Load of position j: how many features chose j among their s positions.

## Setting

- m features, n positions (n ≤ m), π a fixed permutation of the features.
- Output code: c′₁, …, c′ₘ ∈ {0,1}ⁿ with independent Bernoulli(p) entries, L = pn.
- Input code: h₁, …, hₘ ∈ {0,1}ⁿ with independent Bernoulli(q) entries, K₀ = qn, independent of
  the output code. This is Adler and Shavit's kind of input code. The input for active set A is
  x = Σ_{k∈A} h_k.
- Readout: feature j is read as active iff c′ⱼ has at least one 1 and 2⟨c′ⱼ, y⟩ ≥ |c′ⱼ|. This is
  Adler–Shavit's decoder, which divides by |c′ⱼ|, so an all-zero pattern is never read.
- Correctness for A: the features read as active are exactly π(A).

## Construction

Constants: v ≥ 1; 0 < ε < 1 < β; r₀ = 2v + 2; an integer s ≥ 2βr₀/ε; ℓ = ⌈εL⌉; u = ⌊βL⌋;
θ = ⌈K₀/2⌉; F = ⌈m/n⌉.

1. Chosen positions (deterministic). Identify positions with ℤ_n. Give feature number i the
   offset i mod n, so each offset is used by at most F features. U_k is the first s positions of
   supp(c′_{π(k)}) in the cyclic order o_k, o_k + 1, …, o_k + n − 1 (all of the support if it has
   fewer than s positions). In Lean: `firstS`.
2. W ∈ {0,1}^{n×n}: W[j][i] = 1 iff some feature k has j ∈ U_k and h_k(i) = 1. In Lean: `Wm`,
   `row`.
3. a = W x; z_j = ReLU(a_j − θ + 1) − ReLU(a_j − θ), which is 1 if a_j ≥ θ and 0 otherwise.
4. y = w·z, with w a positive integer such that u ≤ 2sw and 2r₀w < ℓ. In Lean: `yout`.

As a network: input layer of width n; a hidden layer of 2n ReLUs (two copies of W, biases
−(θ−1) and −θ); an output layer combining each pair with weights ±w. All weights are integers;
the n² entries of W are 0 or 1; only O(n) weights are larger (θ and w, each O(log m)). In the
bit-cost model of the Lean files (cost 1 for a zero weight, 3 + 2·log₂|a| otherwise) the network
costs at most 12n(2n+1) + 8n·log₂ M bits, where M ≥ θ, |1 − θ|, w (Lean: `netC_mem_nets`).
That is O(n²) bits.

## Theorem C

Let 𝒜 be the family of active sets with 1 ≤ |A| ≤ v (|𝒜| ≤ 2m^v for m ≥ 2). The empty set needs no event:
then a = 0 < θ, so y = 0 and nothing is read. K₀ is an integer. If u ≤ 2sw,
2r₀w < ℓ, w > 0, ℓ > 0 and s ≤ ℓ, then the probability that the network decodes some A ∈ 𝒜
wrongly is at most

```
m·[P(Bin(n,p) < ℓ) + P(Bin(n,p) > u)]                (E1, output sizes)
+ m·[P(Bin(n,q) < θ) + P(Bin(n,q) > 2K₀)]            (E1′, input sizes)
+ n·e^{Fs}/2^{2Fs}                                     (E4, loads)
+ |𝒜|·m·C(vs, r₀+1)·p^{r₀+1}                          (E3, shares)
+ |𝒜|·n·C(v·2Fs·2K₀, θ)·q^θ                            (E2, false positives)
```

This is `thresholdC_main` in Lean, with t = 2Fs and h_max = 2K₀.

**Asymptotic form.** Fix v and a > 1. Pick ε and β with a(1 − ε + ε ln ε) > 1 and
a(β ln β − β + 1) > 1 (possible because 1 − ε + ε ln ε → 1 as ε → 0 and β ln β − β + 1 → ∞),
then s = ⌈2βr₀/ε⌉. Let a·ln m ≤ L ≤ (ln m)², K₀ = ⌈2(v+3) log₂ m⌉ and
n = ⌈√(32e·v·s·m·K₀)⌉. Then the bound tends to 0 as m → ∞. So a network with 2n = Θ(√(m log m))
hidden neurons and O(m log m) bits computes Neural Permutation under threshold readout, for
Bernoulli input and output codes, for every input with at most v active features. The statement is for
each π separately, the network may depend on both codes, and "large m" depends on v and a. With
Theorem A the number of bits is tight up to a constant factor, and so is the width among networks of
constant depth with O(1) bits per parameter on average.

**Why a > 1 is the right range.** If L ≤ (1 − η) ln m for a fixed η > 0, then with probability
tending to 1 some output pattern is all zeros. No readout ever reads a zero pattern (the
threshold rule needs at least one 1), so no network of any size solves the problem. Here n → ∞, so that
p = L/n is small. The Lean statement `sparse_fails` asks for p ≤ (1 − a)/2. Without such a condition the
claim is false: for n = 1 and p = 1 no pattern is zero.

Proof: P(no zero pattern) = (1 − (1−p)ⁿ)^m ≤ exp(−m(1−p)ⁿ). For p ≤ 1/2, ln(1−p) ≥ −p − p², so
(1−p)ⁿ ≥ exp(−L(1+p)) ≥ m^{−(1−η)(1+p)}. Since p = L/n → 0, eventually (1−η)(1+p) ≤ 1 − η/2,
so m(1−p)ⁿ ≥ m^{η/2} → ∞.

Theorem C does not cover L = (1 + o(1)) ln m (Theorem D does) or L > (ln m)².

## Proof

Events:

- E1: every |c′ⱼ| lies in [ℓ, u].
- E1′: every |h_k| lies in [θ, 2K₀].
- E4: every load is below 2Fs.
- E3: for every A ∈ 𝒜 and every j ∉ π(A), |c′ⱼ ∩ ∪_{k∈A} U_k| ≤ r₀.
- E2: for every A ∈ 𝒜 and every position j outside ∪_{k∈A} U_k, it is not the case that both
  a_j ≥ θ and |row j| ≤ 2Fs·2K₀.

**Step 1: the events give correctness** (Lean: `decode_correct`, used inside
`thresholdC_main`). Fix A.
- If j ∈ U_k for some k ∈ A, row j of W contains supp(h_k), so a_j ≥ |h_k| ≥ θ and z_j = 1.
- If j is in no such U_k: on E1′ ∩ E4, |row j| ≤ (load of j)·2K₀ < 2Fs·2K₀, so E2 forces
  a_j < θ and z_j = 0.
- Hence y = w·1_U with U = ∪_{k∈A} U_k.
- For k ∈ A: |c′_{π(k)}| ≥ ℓ ≥ s, so U_k has s positions, all inside c′_{π(k)}. Then
  2⟨c′_{π(k)}, y⟩ ≥ 2ws ≥ u ≥ |c′_{π(k)}|.
- For j ∉ π(A): 2⟨c′ⱼ, y⟩ = 2w·|c′ⱼ ∩ U| ≤ 2w·r₀ < ℓ ≤ |c′ⱼ|.

**Step 2: E1 and E1′** (Lean: `E1_union`). A union bound over the patterns, and over the input
sets.

**Step 3: E4** (Lean: `sum_offsets_le`, `load_tail`).
- U_k depends only on c′_{π(k)}, so the events j ∈ U_k are independent over k.
- Shifting positions by o maps the rule with offset 0 on the shifted column to the rule with
  offset o, and the shifted column has the same law. (This is an identity of probabilities, not of
  the counts for one fixed column.) So, summed over all n offsets, position j
  is chosen with total probability E|U(0, x)| ≤ s.
- Each offset is used by at most F features, so E[load of j] ≤ Fs.
- E[2^{load}] = ∏_k (1 + P(j ∈ U_k)) ≤ e^{Fs}, so P(load ≥ 2Fs) ≤ e^{Fs}/2^{2Fs}. Union over
  the n positions.

**Step 4: E3** (Lean: `share_bound`, `E3_union`). Fix A and j ∉ π(A). The set ∪_{k∈A} U_k
depends only on columns other than c′ⱼ and has at most vs positions. Each (r₀+1)-subset of it
lies inside c′ⱼ with probability p^{r₀+1}, independently of that set (Lean: `GW_indep`,
`Wt_contain`). Union over A and j.

**Step 5: E2** (Lean: `E2_bound`). Fix the output code (which fixes every U_k), A, and a
position j outside ∪_{k∈A} U_k. Row j depends only on input sets of features outside A, and
a_j = Σ_{k∈A} |supp(h_k) ∩ row j|. If a_j ≥ θ, some θ of the pairs (k, i) with k ∈ A and
i ∈ row j have h_k(i) = 1. Each fixed θ-set of pairs is all ones with probability q^θ,
independently of the row, and there are at most C(v·|row j|, θ) of them. Union over A and j,
and average over the output code.

**Step 6.** Failure lies in the union of the complements, so the sum bounds it. ∎

**Tail bounds and the limit (in Lean: `SharpEst.lean`, `thresholdC_limit`).**
- `lower_tail` and `moment_le_exp` with λ = ε give, since ℓ − 1 < εL,
  P(Bin(n,p) < ℓ) ≤ e^{L(ε−1)}·ε^{−εL} = exp(−L(1 − ε + ε ln ε)) ≤ m^{−a(1−ε+ε ln ε)}.
- `upper_tail` with λ = β gives, since u + 1 > βL,
  P(Bin(n,p) > u) ≤ exp(−L(β ln β − β + 1)) ≤ m^{−a(β ln β−β+1)}.
- So the E1 term is at most m^{1−a(1−ε+ε ln ε)} + m^{1−a(β ln β−β+1)} → 0.
- The same bounds with λ = 1/2 and λ = 2 make the E1′ term at most
  m·(e^{−0.15K₀} + e^{−0.38K₀}) → 0, since K₀ ≥ 2(v+3) log₂ m.
- E4: Fs ≥ sm/n ≍ √(m/log m), and e/4 < 1, so n·(e/4)^{Fs} → 0.
- E3: |𝒜|·m·C(vs, r₀+1)·p^{r₀+1} ≤ 2m^{v+1}·C(vs, r₀+1)·(L/n)^{2v+3} ≍ m^{−1/2}·polylog(m) → 0.
- E2: C(N, θ)·q^θ ≤ (eNq/θ)^θ with N = 4vFsK₀ and q = K₀/n. Using θ ≥ K₀/2 and F ≤ 2m/n:
  eNq/θ ≤ 8e·v·F·s·K₀/n ≤ 16e·v·s·m·K₀/n² ≤ 1/2. So the term is at most
  2m^v·n·2^{−θ} ≤ 2n·m^{−3} → 0.
- An integer w exists: u/(2s) ≤ βL/(2s) and ℓ/(2r₀) ≥ εL/(2r₀). The interval between these has
  length at least εL/(4r₀) ≥ 1 once L ≥ 4r₀/ε, and s ≤ εL ≤ ℓ once L ≥ s/ε. Both hold for
  large m.

## What is checked where

| Part | Where |
| --- | --- |
| Network, events → exact decoding | Lean: `decode_correct` |
| Moment (Chernoff) tail bounds | Lean: `lower_tail`, `upper_tail`, `moment_le_exp` |
| E1 and E1′ union bounds | Lean: `E1_union` |
| E3 with the union over active sets | Lean: `share_bound`, `E3_union` |
| E2 for every position and active set | Lean: `E2_bound`, inside `thresholdC_main` |
| E4 for the cyclic rule | Lean: `firstS` lemmas, `sum_offsets_le`, `load_tail` |
| Total failure probability ≤ the five terms | Lean: `thresholdC_main` |
| The network is a `Net` (the model of Theorem A) of depth 2 and width 2n, computing exactly this map, with at most 12n(2n+1) + 8n·log₂ M bits | Lean: `netC_yout`, `netC_mem_nets` |
| Tail sums as powers of m, the limit, existence of w, offsets | Lean: `SharpEst.lean`, `exists_off`, `thresholdC_limit` |
| Necessity of a > 1 | Lean: `sparse_fails` |

## What this does and does not show

- For Neural Permutation it closes the √(log m) gap between Adler and Shavit's bounds if the output only has
  to be read by their threshold decoder. This is for their kind of input and output codes and any fixed
  sparsity v. It does not do so in their format, in which the code of the answer is written exactly, and it
  says nothing about ANDs. The extra factor comes only
  from exact writing (Theorem 3(c) and Corollary 4 of the paper).
- It covers a ln m ≤ L ≤ (ln m)² with a > 1. Below (1 − η) ln m the problem cannot be solved
  at all. The window L = (1 + o(1)) ln m is settled by Theorem D (`sharp-threshold.md`).
- Chaining. The output lights s positions of the next code, not the whole pattern. Feeding this
  into a second associative memory directly does not seem to work at this width. A block of constant
  depth that looks the features up in a table does work: Theorem E (`stacking.md`).
- The constants are large and the error bound is small only for large m. The numerical check
  below uses practical constants and tests the mechanism, not the theorem's constants.

## Numerical check (mechanism only, practical constants)

The scripts for this table and the one at the end were not kept, so these two tables cannot be rerun from
the repository. They are superseded by the experiment in [`programs/practical-size`](../programs/practical-size),
which comes with its code.

This used the earlier random choice of the s positions (not the cyclic rule) and a
constant-weight input code with K = 16; m = 4096, n = 2400.

| Active features | s | L | Positions missing | Spurious positions | Decoding failures |
| --- | --- | --- | --- | --- | --- |
| 1 (all 4096) | 8 | 40 | 0 | 0 | 4 of 4096 |
| 1 (all 4096) | 8 | 80 | 0 | 0 | 27 of 4096 |
| 1 (all 4096) | 8 | 160 | 0 | 0 | 10 of 4096 |
| 2 (3000 random pairs) | 8 | 40 | 0 | 0 | 857 of 3000 |
| 2 (3000 random pairs) | 14 | 60 | 0 | 154 | 13 of 3000 |
| 2 (3000 random pairs) | 14 | 100 | 0 | 117 | 2 of 3000 |

With no spurious positions the output is exactly w·1_U, so every decoding failure in those rows
is a wrong pattern reaching half its ones through its share of U (the events E1 and E3 rule
out). The spurious positions in the s = 14 rows appear because n = 2400 is below the theorem's
requirement on n.

## ±1 output codes

Setting. Each output entry is 0, +1 or −1 with probabilities 1 − p, p/2, p/2, independently. In
Lean a ±1 column is a pair (x, g) of 0/1 columns: x marks the nonzero entries (Bernoulli p), g
the signs (Bernoulli 1/2). Readout: column j is read as active iff 2⟨c′ⱼ, y⟩ ≥ (number of
nonzero entries of c′ⱼ), the same normalized threshold as before (Lean: `thrS`).

**Lower bound (Lean: `thresholdA_gen`, `thresholdA_gen_bits`, `thresholdA_signed`).** Theorem A
holds for any law of the output columns and any capture rule. So for ±1 codes too, success
probability at least 1/2 forces m·log₂ m ≤ B + 1.

**Upper bound (Lean: `decodeS_correct`, `meet_code_law`, `thresholdCS_main`).**
- Same network. Feature k chooses the first s entries equal to +1 of its target column, in its
  cyclic order. The network's outputs are nonnegative (every layer ends in a ReLU), so it can
  only use +1 entries.
- New point. Other active features may light positions where the target has −1, lowering its
  overlap. The event E3 is therefore taken over every column j and the positions chosen by
  active features k with π(k) ≠ j. This bounds both the overlap of a wrong pattern and the loss
  on a target by r₀.
- Correctness then needs u ≤ 2(s − r₀)w and 2r₀w < ℓ.
- The entries equal to +1 form a Bernoulli(p/2) code (`meet_code_law`), so loads and the count
  of +1 entries are handled as before.
- `thresholdCS_main` bounds the failure probability of the actual network by six terms: the E1,
  E1′, E2, E3, E4 terms, plus m·P(Bin(n, p/2) < s), which covers a target with fewer than s
  entries equal to +1.

**Asymptotic form and the right range.**
- Take s with s − r₀ ≥ 2βr₀/ε.
- The new term is at most m·exp(−(L/2)(1 − λ))·λ^{−(s−1)} for any 0 < λ ≤ 1 (`lower_tail`,
  `moment_le_exp`). It tends to 0 when L ≥ a ln m with a > 2: pick λ with a(1 − λ)/2 > 1.
- The other terms behave as in the 0/1 case.
- So for ±1 codes, width Θ(√(m log m)) suffices for a ln m ≤ L ≤ (ln m)² with a > 2. The bits match the lower
  bound up to a constant.

**Why a > 2 here.** A network in this model outputs y ≥ 0. A column with no +1 entry has
⟨c′ⱼ, y⟩ ≤ 0, so it can never be read (it would need at least one nonzero entry and
2⟨c′ⱼ, y⟩ ≥ that number). If L ≤ (2 − η) ln m, some column has no +1 entry with probability
tending to 1, by the same computation as the zero-pattern argument with p/2 in place of p. So
then no network of any size solves the problem. In Lean: `thresholdCS_upper_net` (any ReLU
network succeeds with probability at most (1 − (1 − p/2)ⁿ)^m) and `sparseS_fails` (which asks for
p ≤ (2 − a)/2, as in the 0/1 case).

The window L = (2 + o(1)) ln m is settled by Theorem F (`sign-borderline.md`). A model whose last layer may output negative
values could use the −1 entries too; that variant is not treated here.

**Answer to "do random ±1 codes reach the lower bound?"**
- Under threshold readout, for permutations: yes, for a ln m ≤ L ≤ (ln m)² with a > 2 (Lean:
  `thresholdCS_limit`), and by Theorem F at every L ≤ (ln m)² whenever every column has a +1 entry, up to
  a probability that tends to 0. But plain 0/1 codes already do, for a > 1. The signs are not what closes the gap; the
  readout is.
- Under exact writing: no. `corollary4_signed` gives width at least γ√m·log₂ m for ±1 codes
  too.

## Numerical check of the final construction

Cyclic rule, Bernoulli input code, hidden threshold θ = ⌈K₀/2⌉, as in the theorem; m = 4096.

| Output code | n | K₀ | s | L | Memory fill | Single features failing | Pairs failing |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0/1 | 2400 | 20 | 8 | 60 | 10.8% | 88 of 4096 | 1900 of 2000 |
| 0/1 | 6000 | 40 | 8 | 80 | 3.6% | 2 of 4096 | 13 of 2000 |
| ±1 | 6000 | 40 | 10 | 120 | 4.4% | 1 of 4096 | 3 of 2000 |

At n = 2400 the memory is too full for a threshold of half the expected input size: with two
active features, many spurious positions fire. The theorem's condition n² ≥ 32e·v·s·m·K₀ exists
to keep the memory sparse. With a sparser memory (n = 6000) almost everything decodes, for 0/1
and for ±1 codes. These sizes are still far below the theorem's constants, so the few
remaining failures are expected and say nothing against it. (With n = 6000 > m = 4096 this run does not show
any saving of space; `programs/practical-size` does.)
