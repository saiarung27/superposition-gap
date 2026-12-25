# Theorem D: Neural Permutation under threshold readout, at every density up to (ln m)²

Status: proved on paper (below) and in Lean, including the limit. The Lean statements are
`thresholdD_limit` (what the network achieves) and `thresholdD_upper` (nothing can do better) in
`formal/SuperGap/SharpLimit.lean`. No expert has reviewed the proof yet.

The Lean version uses slightly different constants (r₀ = r₁ = 2v + 2, r = 3, s = 1600(v + 1),
K = ⌈5(v + 1) ln m⌉, n = ⌈√(4·10⁶ (v + 1)³ m ln m)⌉). The argument is the same.

## Plain summary

Theorem C needed the patterns to have at least a·ln m ones with a > 1. Theorem D removes that
condition. It shows that the network of width Θ(√(m log m)) succeeds with probability equal,
up to a vanishing error, to the probability that no output pattern is all zeros. A zero
pattern can never be read by any network, so nothing can do better. This gives the exact
answer, up to an error that tends to 0, at every density L ≤ (ln m)², including the window L ≈ ln m that
Theorem C left open. Denser codes, ANDs and exact writing are not covered.

The one change: features whose target pattern is short (fewer than εL ones) light every one of
their target's positions with weight 1. These positions form a small reserved set F, and every
other feature avoids F.

## Setting

As in Theorem C (0/1 output code with entries Bernoulli(p), L = pn; Bernoulli(q) input code,
K₀ = qn; at most v active features; Adler–Shavit's threshold readout), with L ≤ (ln m)².

Write E₀ for the event that every output pattern has at least one 1.

## Theorem D

For fixed v there are constants (below) and a network family of width 2n = Θ(√(m log m)) and
O(m log m) bits such that

P(the network decodes every active set of size ≤ v correctly) ≥ P(E₀) − o(1),

uniformly over L ≤ (ln m)². In the other direction, for every network of every size,
P(correct) ≤ P(E₀). So the best success probability is P(E₀) + o(1), and
P(E₀) = (1 − (1−p)ⁿ)^m. For example, at L = ln m + c this tends to exp(−e^{−c}).

**Necessity (exact, any network).** If pattern j is all zeros, the readout never declares j
active (it needs at least one 1). The active set {π⁻¹(j)} must be read as {j}, so it fails.

## Constants

- v ≥ 1 fixed; r₀ = r₁ = 2v + 2; r = 3.
- ε = 0.01, so h(ε) = 1 − ε + ε ln ε ≥ 0.94. β = 4, so g(β) = β ln β − β + 1 ≥ 2.54.
- t* = ⌈εL⌉. A pattern is **short** if it has fewer than t* ones, **long** otherwise.
- s = ⌈2βr₀/ε⌉ + 1.
- K₀ = ⌈2(v+3) log₂ m⌉, θ = ⌈K₀/2⌉, F_off = ⌈m/n⌉, and n = ⌈√(32e·v·(s+r)·m·K₀)⌉.
- w is an integer in [βL/(2s), (t* − 2r₁)/(2r₀)). This interval has length at least
  εL/(4r₀) − r₁/r₀ ≥ 1 when L ≥ 0.9 ln m and m is large (depending on v). For smaller L take w = 1. The
  network is then of no use, but there is also nothing to prove (Step 2).

## Construction

- F = the union of the supports of all short patterns (the reserved positions).
- Long target (feature k with c′_{π(k)} long): U_k = the first s ones of c′_{π(k)} outside F, in
  the cyclic order from k's offset.
- Short target: U_k = all ones of c′_{π(k)}. These lie in F.
- The memory W, the hidden threshold θ and the input code are as in Theorem C.
- Output weight per position: y_j = w·z_j if j ∉ F, and y_j = z_j if j ∈ F.

## Events

- E₀: no pattern is all zeros.
- E1hi: every pattern has at most βL ones.
- E_S: the number of short patterns is at most N* = m^{0.2}. Then |F| ≤ N*·t*.
- E5: the supports of distinct short patterns are disjoint.
- E6: every pattern has at most r ones in F_{−j}, where F_{−j} is the union of the supports of
  short patterns other than j.
- E3L: for every active set A and every **long** pattern j ∉ π(A), pattern j has at most r₀ ones
  among the positions chosen by long targets of A. (Short wrong patterns need no share bound:
  they lie in F, which long targets avoid.)
- E3S: for every A and every long pattern j ∉ π(A), pattern j has at most r₁ ones among the
  supports of short targets of A.
- E1′, E2: input sizes and no false positives, as in Theorem C.
- E4: every position is in the first s + r ones (in the cyclic order) of fewer than 2F_off(s + r) features.
  For a long target this set contains U_k on E6. For a short target it need not, but the positions of short
  targets lie in F, and by E5 a position of F is chosen by one feature only. So on E5 ∩ E6 ∩ E4 every
  position has load below 2F_off(s + r).

## Step 1: the events imply correctness

Let L ≥ 0.9 ln m and m large. Fix A with |A| ≤ v (for A = ∅ nothing is lit and nothing is read). By E2 the lit set is exactly U = ∪_{k∈A} U_k.

- **Long target k.** U_k is defined: c′_{π(k)} has at least t* ones and, by E6, at most r of them
  in F (for a long pattern, F = F_{−π(k)}). So at least t* − r ≥ s ones lie outside F. Then
  2⟨c′_{π(k)}, y⟩ ≥ 2ws ≥ βL ≥ |c′_{π(k)}| (by E1hi).
- **Short target k.** By E₀ it has t ≥ 1 ones, all lit with weight 1. So 2⟨c′_{π(k)}, y⟩ ≥ 2t ≥ t.
- **Long wrong pattern j.** Its ones in U \ F are at most r₀ (E3L) and carry weight w. Its ones
  in U ∩ F lie among the supports of short targets of A: at most r₁ of them (E3S), weight 1. So
  2⟨c′ⱼ, y⟩ ≤ 2(wr₀ + r₁) < t* ≤ |c′ⱼ|.
- **Short wrong pattern j.** Its support lies in F. Long targets light nothing in F. The supports
  of short targets of A are disjoint from it (E5). So ⟨c′ⱼ, y⟩ = 0 < |c′ⱼ|/2, since |c′ⱼ| ≥ 1
  by E₀.

So on all the events the readout returns exactly π(A).

## Step 2: each event except E₀ fails with probability o(1)

We may assume L ≥ 0.9 ln m. Otherwise P(E₀) ≤ exp(−m(1−p)ⁿ), which is increasing in p, and at L = 0.9 ln m
it is at most exp(−m^{0.05}) for large m. So P(E₀) → 0 uniformly over these L, and P(correct) ≥ 0 is enough.

- **E1hi.** By the upper tail bound with λ = β: at most m·e^{−L g(β)} ≤ m^{1 − 0.9·2.54} → 0.
- **E_S.** E[#short] = m·P(Bin(n,p) < t*) ≤ m·e^{−L h(ε)} ≤ m^{1 − 0.9·0.94} ≤ m^{0.16}. By
  Markov's inequality, P(#short > m^{0.2}) ≤ m^{−0.04} → 0.
- **E5.** For two patterns i ≠ j: P(both short and sharing a position) ≤ Σ_positions
  P(both have a 1 there and both are short) ≤ n·p²·P(Bin(n−1, p) < t*)². Since
  P(Bin(n−1,p) < t*) ≤ P(Bin(n,p) < t*)/(1−p), this is at most 4n·p²·e^{−2Lh(ε)} for p ≤ 1/2.
  Summed over pairs: at most 2m²·(L²/n)·m^{−1.8·0.94} ≤ m^{0.31}·L²/n → 0, since
  n ≥ √m and L ≤ (ln m)².
- **E6.** Fix j. F_{−j} depends only on columns other than j. E_S implies |F_{−j}| ≤ N*·t*, and this last
  condition does not involve column j, so we may bound the probability of it instead of E_S. So P(E_S and pattern j has at least r + 1 = 4 ones in F_{−j}) ≤ (N*·t*·p)⁴. Since
  N*·t*·p ≤ m^{0.2}·L²/n ≤ m^{−0.3}·(ln m)⁴, the union over m columns is at most
  m^{1−1.2}·polylog(m) → 0.
- **E3L.** Fix A and j ∉ π(A), and let U′ be the positions that long targets of A would choose if
  F were replaced by F_{−j} (each choosing at most s ones). U′ depends only on columns other than
  j and has at most vs positions. When c′ⱼ is long, F = F_{−j}, so U′ is the actual set. So
  P(c′ⱼ long and has ≥ r₀ + 1 ones in the chosen set) ≤ P(|c′ⱼ ∩ U′| ≥ r₀ + 1), and the share
  bound of Theorem C applies (`share_bound`). The union over A and j is at most
  2m^{v+1}·C(vs, r₀+1)·p^{r₀+1} ≍ m^{−1/2}·polylog(m) → 0.
- **E3S.** Fix A and a long j ∉ π(A). The supports of short targets of A depend only on the
  target columns, have at most v·t* positions in all, and are independent of c′ⱼ. So
  P ≤ C(v·t*, r₁+1)·p^{r₁+1} ≤ (v·t*·p)^{2v+3}. The union over A and j is at most
  2m^{v+1}·(v·L²/n)^{2v+3} ≍ m^{−1/2}·polylog(m) → 0.
- **E4.** On E6, U_k (long k) is contained in the first s + r ones of c′_{π(k)} in its cyclic
  order. That rule depends only on c′_{π(k)}, so the load bound of Theorem C applies with s + r in
  place of s. Positions of F are chosen only by their own short pattern (one feature, by E5).
  So the load bound n·(e/4)^{F_off(s+r)} → 0 holds.
- **E1′ and E2.** As in Theorem C. Row sizes are at most (load)·2K₀ on E1′ ∩ E4, and the choice
  of n makes the E2 term at most 2n·m^{−3}.

Adding these: P(correct) ≥ P(E₀) − Σ P(bad events) = P(E₀) − o(1). ∎

## Width and bits

n² = 32e·v·(s+r)·m·K₀ = Θ(m log m), so the width 2n is Θ(√(m log m)). The network is the same
`netC` with per-position output weights (w or 1). All weights except O(n) of them are 0 or 1,
so it has O(n²) = O(m log m) bits. With Theorem A, the width and the bit count are tight up to
constants.

## What this does and does not cover

- 0/1 output codes, any fixed v, all densities L ≤ (ln m)².
- ±1 output codes: see Theorem F in `sign-borderline.md`, which settles their boundary.
- Lean: yes, the whole theorem with its limit, for 0/1 codes. `thresholdC_limit` and
  `thresholdCS_limit` in `SignedLimit.lean` do the same for Theorem C, for 0/1 and ±1 codes.
- The constants are very large (for v = 1, s = 3201). So the statement is about the limit m → ∞,
  like the bounds of Adler and Shavit. At practical sizes the simulation in
  `threshold-upper-bound.md` is the relevant check.
