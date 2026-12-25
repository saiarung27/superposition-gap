# Theorem C: width √(m log m) suffices under threshold readout

Status: proved on paper below; the deterministic core is in Lean (`ThresholdC.lean`); the
probability estimates are on paper only. Checked numerically (see the last section).

## Plain summary

Adler and Shavit's network for Neural Permutation must write the whole output pattern, all
L ≈ log m ones of it, exactly. That is what costs the extra √(log m) in width.

Under threshold readout the decoder only asks that the output overlap the right pattern in at
least half its ones and every other pattern in less than half. So the network only has to
light up a constant number s of positions of the right pattern, each with weight about L/(2s).
A Willshaw associative memory (a 0/1 matrix plus a threshold) stores "feature k → those s
positions" for all m features in about m·log m binary weights. That is width about √(m log m),
which matches Theorem A up to a constant factor.

## Terms

- Willshaw associative memory: a 0/1 matrix W built by setting W[j][i] = 1 whenever some stored
  pair has input position i and output position j; an output unit fires when every active input
  position connects to it.
- Active set A: the set of input features that are on (at most v of them).
- Share: the number of lit output positions that fall inside a given pattern.

## Setting

- m features, network width parameter n (input dimension n, one hidden layer of 2n ReLUs,
  output dimension n). π is a fixed permutation of the features.
- Output code: c′₁, …, c′ₘ ∈ {0,1}ⁿ with independent Bernoulli(p) entries, L = pn.
- Input code (our choice): h₁, …, hₘ independent, each a uniformly random K-element subset of
  [n], independent of the output code. The input for active set A is x = Σ_{k∈A} 1_{h_k}.
- Readout: feature j is read as active iff 2⟨c′ⱼ, y⟩ ≥ |c′ⱼ| (Adler–Shavit's decoder, `thr`).
- Correctness for A: the features read as active are exactly π(A).

## Construction

Fix v ≥ 1 and put r₀ = 2v + 2 and s = 2r₀ + 2 = 4v + 6.

1. For each k, let U_k be a uniformly random s-subset of supp(c′_{π(k)}) (of [n] if that
   support has fewer than s positions), with fresh randomness for each k.
2. W ∈ {0,1}^{n×n}: W[j][i] = 1 iff some k has j ∈ U_k and i ∈ h_k.
3. a = W x; z_j = ReLU(a_j − K + 1) − ReLU(a_j − K). Since a_j is an integer, z_j = 1 if
   a_j ≥ K and z_j = 0 otherwise.
4. y = w·z, with w a positive integer chosen below.

Weights: W is 0/1; the hidden biases are K − 1 and K; the output weights are ±w. So the
description length is O(n²) bits.

## Theorem C

Let δ = 1/3, K = ⌈(v+3) log₂ m⌉, and suppose

- (D1) L ≥ 54 ln m and L ≥ 3(v+1)(4v+6) (that is, L ≥ (3/2)·r₀·s),
- (D2) n² ≥ 4e·v·s·m·K.

Then there is an integer w ≥ 1 such that, with probability at least

1 − 2/m − 2m^{v+1}·C(vs, r₀+1)·(L/n)^{r₀+1} − n·exp(−sm/(3n)) − 2n·m^{−3}

over the codes and the choice of the U_k, the network is correct for every active set A with
|A| ≤ v.

With n = ⌈√(4e·v·s·m·K)⌉ and L = Θ(log m) (L ≥ 54 ln m), every error term tends to 0 as
m → ∞. So width 2n = Θ(√(m log m)) suffices, with O(n²) = O(m log m) bits. With Theorem A
(at least m log₂ m − 1 bits, so width Ω(√(m log m)) when weights take O(1) bits each), this is
tight up to a constant factor that depends on v.

## Proof

Three events.

- E1 (sizes): every |c′ⱼ| lies in [(1−δ)L, (1+δ)L] = [2L/3, 4L/3].
- E2 (no false positives): for every A with |A| ≤ v and every output position j outside
  ∪_{k∈A} U_k, a_j < K.
- E3 (small shares): for every A with |A| ≤ v and every j ∉ π(A),
  |c′ⱼ ∩ ∪_{k∈A} U_k| ≤ r₀.

**Step 1: choice of w.** We need s·w ≥ (1+δ)L/2 = 2L/3 and r₀·w < (1−δ)L/2 = L/3, that is
w ∈ [2L/(3s), L/(3r₀)). Its length is (L/3)(1/r₀ − 2/s) = (L/3)·(s − 2r₀)/(r₀ s)
= 2L/(3 r₀ s) ≥ 1 by (D1). A half-open interval of length at least 1 contains an integer, and
that integer is at least 2L/(3s) > 0.

**Step 2: E1, E2, E3 together give correctness.** Fix A with |A| ≤ v.

- Lit positions. If j ∈ U_k for some k ∈ A, then W[j][i] = 1 for every i ∈ h_k, so
  a_j ≥ |h_k| = K and z_j = 1. If j is outside every U_k (k ∈ A), then a_j < K by E2, so
  z_j = 0. Hence y = w·1_U with U = ∪_{k∈A} U_k.
- Right features are read. For k ∈ A: by E1, |c′_{π(k)}| ≥ 2L/3 ≥ s (by D1), so
  U_k ⊆ supp(c′_{π(k)}). Then ⟨c′_{π(k)}, y⟩ ≥ w·s ≥ 2L/3 ≥ |c′_{π(k)}|/2 by E1.
- No other feature is read. For j ∉ π(A): ⟨c′ⱼ, y⟩ = w·|c′ⱼ ∩ U| ≤ w·r₀ < L/3 ≤ |c′ⱼ|/2 by
  E3 and E1.

**Step 3: P(not E1) ≤ 2/m.** |c′ⱼ| is Binomial(n, p) with mean L. By the Chernoff bound,
P(||c′ⱼ| − L| ≥ δL) ≤ 2exp(−δ²L/3) = 2exp(−L/27) ≤ 2m⁻² by (D1). A union over the m
columns gives 2/m.

**Step 4: P(not E3) ≤ 2m^{v+1}·C(vs, r₀+1)·p^{r₀+1}.** Fix A and j ∉ π(A). The set
U = ∪_{k∈A} U_k depends only on the columns c′_{π(k)} (k ∈ A) and on fresh randomness, so it
is independent of c′ⱼ, and |U| ≤ vs. A share of at least r₀ + 1 means some (r₀+1)-subset of
U lies inside c′ⱼ. There are at most C(vs, r₀+1) such subsets, each inside c′ⱼ with
probability p^{r₀+1}. There are at most 2m^v choices of A (m ≥ 2) and m choices of j.

**Step 5: the load on each output position.** Let N_j be the number of k with j ∈ U_k. By the
symmetry of positions, P(j ∈ U_k) = s/n, and these events are independent over k. So N_j is
Binomial(m, s/n) with mean μ = sm/n, and by the Chernoff bound P(N_j > 2μ) ≤ exp(−μ/3).
A union over the n positions gives at most n·exp(−sm/(3n)).

**Step 6: P(not E2 and all N_j ≤ 2μ) ≤ 2n·m⁻³.** Fix A and j outside ∪_{k∈A} U_k. Row j of W
is the set R = ∪{h_{k′} : j ∈ U_{k′}}; no k′ ∈ A appears, so R depends only on input sets of
features outside A and is independent of {h_k : k ∈ A}. Also |R| ≤ K·N_j ≤ 2smK/n, so
ρ := |R|/n ≤ 2smK/n² ≤ 1/(2ev) by (D2).

Now a_j = Σ_{k∈A} |h_k ∩ R|. Write each h_k as a uniformly random ordered K-tuple of distinct
positions; that gives |A|·K ≤ vK slots. If a_j ≥ K, then some K slots all land in R. For a
fixed set of K slots, split among the features as K_k slots for feature k, the chance that
all land in R is ∏_k (|R|)_{K_k}/(n)_{K_k} ≤ ρ^K. There are at most C(vK, K) ≤ (ev)^K slot
sets, so P(a_j ≥ K) ≤ (evρ)^K ≤ 2^{−K} ≤ m^{−(v+3)}. A union over at most 2m^v sets A and n
positions j gives 2n·m⁻³.

**Step 7.** P(failure) ≤ P(not E1) + P(not E3) + P(some N_j > 2μ) + P(not E2, all N_j ≤ 2μ),
which is the bound in the theorem. ∎

**Limit.** With n² ≍ m log m and L ≍ log m: (L/n)^{r₀+1}·m^{v+1} ≍ m^{v+1−(2v+3)/2}·polylog(m)
= m^{−1/2}·polylog(m) → 0. Also sm/(3n) ≍ √(m/log m), so n·exp(−sm/(3n)) → 0, and
2/m + 2n·m⁻³ → 0.

## What this does and does not show

- It shows that under threshold readout, the √(log m) gap between Adler–Shavit's bounds closes:
  Θ(√(m log m)) neurons, Θ(m log m) bits. The extra factor comes only from exact writing
  (Theorem 3(c) and Corollary 4 of the paper).
- The input code here is a random constant-weight code chosen by us. Adler and Shavit use a
  Bernoulli input code; that case is not proved here.
- The output y is not in the code's own format (it lights s positions, not all of c′_{π(k)}), so
  this network cannot be chained as it stands with the same input format. Chaining is not
  addressed.
- The constants are large (for v = 1: s = 10, about 435·m·log₂ m weights, L ≥ 54 ln m), and the
  error bound becomes small only for very large m. The numerical check below uses smaller,
  practical constants and tests the mechanism, not the constants of the theorem.

## Numerical check (mechanism only, practical constants)

Same construction, m = 4096, n = 2400, K = 16 (the theorem's constants are far larger).

| Active features | s | L | Positions missing | Spurious positions | Decoding failures |
| --- | --- | --- | --- | --- | --- |
| 1 (all 4096) | 8 | 40 | 0 | 0 | 4 of 4096 |
| 1 (all 4096) | 8 | 80 | 0 | 0 | 27 of 4096 |
| 1 (all 4096) | 8 | 160 | 0 | 0 | 10 of 4096 |
| 2 (3000 random pairs) | 8 | 40 | 0 | 0 | 857 of 3000 |
| 2 (3000 random pairs) | 14 | 60 | 0 | 154 | 13 of 3000 |
| 2 (3000 random pairs) | 14 | 100 | 0 | 117 | 2 of 3000 |

With no spurious positions the output is exactly w·1_U. So every decoding failure in those rows
is a wrong pattern reaching half its ones through its share of U: the kind of event that E1
and E3 rule out, and whose bounds only take effect at large m. With two active features,
s = 8 is below the theorem's s = 4v + 6 = 14; at s = 14 failures drop from 857 to 13 of 3000 (L = 60) and 2 of 3000 (L = 100).
The spurious positions in the s = 14 rows (154 and 117) appear because n = 2400 is below the theorem's requirement
n² ≥ 4e·v·s·m·K (about n ≥ 4600 here).
