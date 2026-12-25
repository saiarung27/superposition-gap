# Threshold readout and the superposition log gap: proofs

Dec 24, 2026 · Sai Arun Gunuganti

## Summary

When the network’s output only has to be read correctly (threshold readout), the counting method gives a lower bound of about m·log₂ m bits, and it cannot give more than about 2m·log₂ m at the widths that matter. So it cannot recover the extra √log m factor that exact writing forces. Both directions are proved below with explicit constants. Everything here is about permutations of the features.

This note covers Theorems A and B in full and Theorem C in outline. Later notes: `threshold-upper-bound.md` (Theorem C), `sharp-threshold.md` (Theorem D), `stacking.md` (Theorem E), `sign-borderline.md` (Theorem F), `gates.md` (Theorem G, AND gates).

**Proved here (on paper, every step written out, and in Lean):**

- **Theorem A.** Under threshold readout with a random output code, a network that reads correctly with probability at least 1/2 needs at least m·log₂ m − 1 bits. This is the counting argument of Adler and Shavit, carried out for the looser rule. The statement differs from theirs: the permutation is fixed and the output code is random and independent of the input code.
- **Theorem B.** For any code with at least 13 ones per feature on average, and a code length d meeting stated size conditions, there are outputs under which the counting method cannot demand more than log₂(2(d+1)) + 3·log₂(d/11) bits per feature, which is less than 4·log₂ d.
- **Consequence.** Exact writing costs about (L/2)·log₂(1/p) bits per feature (Theorem 3(c) of the paper), which carries an extra factor of log(d/L). Threshold readout removes that factor from what counting can prove.
- **Theorem C.** A depth-2 ReLU network of width Θ(√(m log m)) and O(m log m) bits decodes correctly under threshold readout, for permutations, Bernoulli input and output codes with a ln m ≤ L ≤ (ln m)² (a > 1), and up to v active features. So Theorem A is tight up to a constant factor.

**Not proved:**

- Theorem B says nothing about codes with fewer than 13 ones per feature on average.
- Nothing in this note is about ANDs, or about writing the output code exactly.

## Glossary

| Term | Plain meaning |
| --- | --- |
| Feature | One thing the network represents, such as “cat”. There are m features. |
| Code, column | Each feature gets a pattern of 0s and 1s of length d, called its column. The code is all m columns. |
| Random code | Each entry of each column is 1 with probability p, independently. L = pd is the average number of 1s per column. |
| Superposition | Storing m features in fewer than m neurons, by overlapping their patterns. |
| Width n | Neurons per layer. The code length satisfies d ≤ n. |
| Bits B | Total description length of the network’s weights. At most 2^B networks have B bits or fewer. (The cost of an entry is the length of a prefix code, so by Kraft’s inequality the bound is 2^B and not 2^(B+1).) |
| Exact writing | The network must output a feature’s column perfectly. |
| Threshold readout | The output y is read by Adler and Shavit’s decoder: feature j is declared active when the overlap ⟨column j, y⟩ is at least half the number of 1s in column j. |
| Reads correctly | For every single active input feature k, the decoder returns exactly the one intended output feature. |
| Counting method | Bound the chance that one fixed network works, multiply by the number of networks (at most 2^B), and conclude B must be large. |
| μ(T) | The probability that a random column lands in the set T. |
| Falling factorial (a)₃ | a(a−1)(a−2). In general (a)ᵣ is the product of r numbers counting down from a. |
| Triple | A set of 3 coordinate positions. |
| Union bound | P(A or B or …) ≤ P(A) + P(B) + … |
| AM–GM inequality | The product of m nonnegative numbers is at most (their average)^m. |

## The model

The setting is the paper’s: a fixed input code, a random output code, and networks counted by their bits. Only the readout rule changes.

1. **Codes.** The input code c is any code, fixed in advance and independent of the output code. The output code c′ has m columns c′₁, …, c′ₘ in {0,1}^d with independent entries, each 1 with probability p. A permutation π of the m features is fixed.
2. **Networks.** A network has integer weights and ReLU layers, as in the paper. Its output on the input code c(k) of feature k is a vector of nonnegative integers; yₖ denotes its first d coordinates. At most 2^B networks have size B bits or less (this is Lean’s card\_nets).
3. **Capture.** For a nonzero column x and a vector y ≥ 0, y captures x when ⟨x, y⟩ ≥ |x|/2, where |x| is the number of 1s in x. S(y) is the set of nonzero columns that y captures.
4. **Reads correctly.** The network reads correctly when, for every k, the columns captured by yₖ are exactly the one column c′\_{π(k)}.
5. **The key sets.** Tₖ = S(yₖ) minus every S(yₗ) with ℓ ≠ k. These are the columns captured by yₖ and by no other output.

A zero column is left out of every S(y): ⟨x, y⟩ ≥ 0 = |x|/2 would hold for every output, so the decoder could never single it out.

## Theorem A: threshold readout still needs m·log₂ m bits

**Statement.** Let m ≥ 2. The probability that some network of size at most B reads correctly is at most 2^B·m^(−m). So if that probability is at least 1/2, then B ≥ m·log₂ m − 1.

**Proof.**

1. Fix one network. Its outputs y₁, …, yₘ depend only on the network and the fixed input code, not on the random output code.
2. The network reads correctly exactly when every column c′*{π(k)} lies in Tₖ. Indeed, reading correctly means c′*{π(k)} is captured by yₖ, and every other column c′ⱼ is not captured by yₖ. Grouping these conditions by column, column c′\_{π(k)} must be captured by yₖ and by no other output, which is the definition of Tₖ. If some column is zero, it is in no S(y) by definition, so the network fails and that column lies in no Tₖ; both sides agree.
3. The columns are independent, so P(this network reads correctly) = μ(T₁)·μ(T₂)·…·μ(Tₘ).
4. The sets T₁, …, Tₘ are pairwise disjoint, because a column in Tₖ is captured by no output other than yₖ. So μ(T₁) + … + μ(Tₘ) ≤ 1.
5. By the AM–GM inequality, the product in step 3 is at most ((μ(T₁) + … + μ(Tₘ))/m)^m ≤ m^(−m).
6. By the union bound over the at most 2^B networks of size at most B, P(some network reads correctly) ≤ 2^B·m^(−m).
7. If this is at least 1/2, then 2^B ≥ m^m/2, so B ≥ m·log₂ m − 1. ∎

With square layers of width n, a constant number of layers and O(1) bits per parameter on average, B is at most a constant times n², so n is at least a constant times √(m·log m). This matches the Adler–Shavit lower bound.

## Theorem B: outputs that make every μ(Tₖ) large

**Statement.** Let m ≥ 2, let L = pd with p < 1, and let q = ⌊d/3⌋. Assume

- (C1) L ≥ 13,
- (C2) q² ≥ m,
- (C3) d ≥ 30,
- (C4) d ≥ 8(L+1)²,
- (C5) d³ ≥ 8m(L+1)³.

Let τ be a most likely value of |x| for a random column x. Then there are outputs y₁, …, yₘ with nonnegative integer entries such that, for every k,

```latex
\mu(T_k) \ge \frac{1}{2(d+1)}\left(\frac{\tau-2}{d}\right)^3
```

Since τ ≥ 12 (step 1), this is at least 11³/(2(d+1)d³).

**Proof.**

1. **The common count τ.** |x| takes d+1 values, so the most likely one has P(|x| = τ) ≥ 1/(d+1). For k < d, P(|x| = k+1)/P(|x| = k) = (d−k)p/((k+1)(1−p)), which is at least 1 exactly when k+1 ≤ (d+1)p. So a most likely value satisfies (d+1)p − 1 ≤ τ ≤ (d+1)p, that is L + p − 1 ≤ τ ≤ L + p. With (C1), 12 ≤ τ ≤ L+1, and τ < d by (C4).
2. **The weight.** Let w = ⌈τ/6⌉. Then 3w ≥ τ/2. Also 2w ≤ 2(τ/6 + 5/6) = τ/3 + 5/3, which is less than τ/2 because τ > 10. So 3w ≥ τ/2 > 2w.
3. **The triples.** Label the positions 0, …, 3q−1 as pairs (a, i) with 0 ≤ a < q and i ∈ {0, 1, 2}; position i·q + a stands for (a, i). For 0 ≤ a, b < q let P\_{a,b} = {(a,0), (b,1), ((a+b) mod q, 2)}. Any two points of P\_{a,b} determine a and b: the first two give them directly; (a,0) and (c,2) give b = c − a mod q; (b,1) and (c,2) give a = c − b mod q. So two different triples share at most one point. There are q² ≥ m triples by (C2); choose any m of them as P₁, …, Pₘ. Each point lies in exactly q of the q² triples.
4. **The outputs.** Let yₖ = w on the three positions of Pₖ and 0 elsewhere. For a column x with |x| = τ, ⟨x, yₖ⟩ = w·|x ∩ Pₖ|. By step 2 this is at least τ/2 exactly when |x ∩ Pₖ| = 3. So such a column is captured by yₖ exactly when it contains all of Pₖ.
5. **Columns with τ ones.** Given |x| = τ, the set of positions of the ones is uniformly random among all τ-element subsets, because the entries are independent with the same p. For a fixed set U of r positions, P(U ⊆ x given |x| = τ) = (τ)ᵣ/(d)ᵣ.
6. **The union bound.** Given |x| = τ, by step 4, x ∈ Tₖ exactly when x contains Pₖ and contains no other chosen triple. Another chosen triple meets Pₖ in at most one point (step 3). At most 3(q−1) of them meet Pₖ in exactly one point (q−1 others through each of its 3 points), and then the two triples cover 5 positions; at most m are disjoint from Pₖ, covering 6 positions. So

```latex
P(T_k \mid |x|=\tau) \ge \frac{(\tau)_3}{(d)_3}\left(1 - e_1 - e_2\right),\quad e_1 = \frac{3(q-1)(\tau-3)(\tau-4)}{(d-3)(d-4)},\quad e_2 = \frac{m(\tau-3)(\tau-4)(\tau-5)}{(d-3)(d-4)(d-5)}
```

7. **The error terms are at most 1/4 each.** 3(q−1) ≤ d. For d ≥ 14, (d−4)² ≥ d²/2, so e₁ ≤ dτ²/(d−4)² ≤ 2τ²/d ≤ 2(L+1)²/d ≤ 1/4 by (C4). For d ≥ 25, (d−5)³ ≥ d³/2, so e₂ ≤ mτ³/(d−5)³ ≤ 2m(L+1)³/d³ ≤ 1/4 by (C5). Both size conditions hold by (C3).
8. **Conclusion.** So P(Tₖ given |x| = τ) ≥ ½·(τ)₃/(d)₃ ≥ ½·((τ−2)/d)³, using (τ−i)/(d−i) ≥ (τ−2)/d for i ≤ 2. Finally μ(Tₖ) ≥ P(|x| = τ)·P(Tₖ given |x| = τ) ≥ (1/(d+1))·½·((τ−2)/d)³. ∎

## What Theorem B says about the counting method

The counting method cannot prove more than about 4·log₂ d bits per feature under threshold readout. Here “counting method” means one specific argument, the one used for Theorem A. An argument that also uses which outputs a small network can produce is not ruled out. Stated precisely:

The counting method bounds P(some network reads correctly) by 2^B times a bound on μ(T₁)·…·μ(Tₘ) that holds for all outputs y₁, …, yₘ. By Theorem B, outputs exist for which this product is at least

```latex
\left(\frac{(\tau-2)^3}{2(d+1)d^3}\right)^m
```

So the best conclusion this argument can reach is B ≥ m·log₂(2(d+1)d³/(τ−2)³) − 1. Since τ − 2 ≥ 11, this is at most m·(log₂(2(d+1)) + 3·log₂(d/11)), which is less than 4m·log₂ d. At the widths that matter, d is about √(m·log m), so this is about 2m·log₂ m: the same order as Theorem A.

**What this does not say:**

- It does not say a small network exists. The outputs in Theorem B are vectors; whether a network of width O(√(m log m)) can produce outputs like them from the input code is not addressed.
- It does not rule out a lower bound proved by a method other than counting.
- It says nothing about codes with fewer than 13 ones per feature on average, or about code lengths that fail (C2)–(C5).

## Comparison with exact writing

Under exact writing, counting forces an extra factor of log(d/L) per feature; under threshold readout it cannot.

- **Exact writing (Theorem 3(c) and Corollary 4 of the paper, in Lean).** One fixed network writes one determined column, and a column with s ones has probability at most p^s. This gives about (L/2)·log₂(1/p) bits per feature. With L = a·log₂ m and d near √(m log m), that is about (a/4)·log₂ m·log₂ m, which forces width √m·log m.
- **Signed codes (Signed.lean, in Lean).** The same bound holds for any entry law where zero has probability 1−q and each nonzero value has probability at most r. For ±1 codes (q = p, r = p/2) the bound is at least as strong as for 0/1 codes, and Corollary 4’s width bound √m·log m carries over for any fixed injective output format. (If the format uses two outputs per entry, the constant for the code length changes accordingly.) So random signs do not help when the output must be written exactly.
- **Threshold readout (Theorems A and B here, on paper and in Lean).** About log₂ m to 4·log₂ d bits per feature, so counting stops at width √(m·log m).

## Numerical checks

Every check of Theorem B passed at four sizes. These checks catch mistakes; they are not the proof.

At each size the script confirmed that (C1)–(C5) hold, that 3w ≥ τ/2 > 2w, that all 3m position pairs of the triples are distinct (so no two triples share two points), that capture equals containing the whole triple in 3,000 random tests, and that P(|x| = τ) ≥ 1/(d+1). It then measured, by simulation over 4,000 columns, the chance that no other chosen triple lies inside a column containing Pₖ, and compared it with the bound 1 − e₁ − e₂ from step 6. (The script was not kept.) The column “Theorem B” is the bound log₂(2(d+1)) + 3·log₂(d/(τ−2)) of the theorem. The column “Sharper” is −log₂ of P(|x| = τ)·((τ)₃/(d)₃)·(1 − e₁ − e₂), computed exactly from step 6 without the last simplifications.

| d | m | L | τ | Bound 1 − e₁ − e₂ | Simulated | Theorem B, bits per feature | Sharper | log₂ m |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 3,000 | 100,000 | 13 | 13 | 0.967 | 0.984 | 36.8 | 27.1 | 16.6 |
| 3,000 | 1,000,000 | 13 | 13 | 0.943 | 0.947 | 36.8 | 27.2 | 19.9 |
| 6,000 | 1,000,000 | 20 | 20 | 0.936 | 0.959 | 38.7 | 28.5 | 19.9 |
| 12,000 | 4,000,000 | 13 | 13 | 0.991 | 0.994 | 44.8 | 33.1 | 21.9 |

An earlier, superseded construction with random sets of positions (dense codes only, at least 24·ln(16m) ones per feature) was also checked against exact binomial and hypergeometric sums at 8 sizes from m = 2 to m = 2²⁰; every inequality held. Theorem B replaces it because it covers sparse codes and gives a better constant.

## Theorem C: width √(m log m) suffices under threshold readout

Under threshold readout, a ReLU network of depth 2 and width Θ(√(m log m)) with O(m log m) bits computes Neural Permutation for random Bernoulli input and output codes, for every input with at most v active features. With Theorem A this is tight up to a constant factor. So for permutations the extra √(log m) is the price of writing a random code exactly. The density range is a ln m ≤ L ≤ (ln m)².

**Idea in plain words.** The readout only needs the output to overlap the right pattern in half its ones. So the network lights a constant number s of positions of that pattern, each with weight w ≈ L/(2s), instead of all L ≈ log m of them. A Willshaw associative memory (a 0/1 matrix plus a threshold) stores “feature k → its s positions” for all m features in about m·log m binary weights.

**Network.**

- The input code is Bernoulli with K₀ = Θ(log m) expected ones per feature, as in Adler–Shavit.
- Each feature k takes Uₖ: the first s ones of its target pattern c′\_{π(k)} in a cyclic order starting at an offset assigned to k. Each offset is shared by at most ⌈m/n⌉ features. This rule is deterministic.
- W\[j\]\[i\] = 1 when some feature k has j ∈ Uₖ and input position i on.
- The hidden layer computes z\_j = ReLU(a\_j − θ + 1) − ReLU(a\_j − θ) with a = Wx and θ = ⌈K₀/2⌉. The output is y = w·z.

**Statement.**

- Fix v and any a > 1 with a·ln m ≤ L ≤ (ln m)². Choose s = ⌈(4v+4)β/ε⌉, where ε and β depend only on a, and n² ≈ 32e·v·s·m·K₀.
- Then the network decodes every set of at most v active features correctly, with probability tending to 1.
- The failure probability is at most a sum of five terms: pattern sizes, input sizes, loads, shares, and false positives. The repo note gives the explicit formula.
- The condition a > 1 is the right range. If L ≤ (1 − η) ln m, some output pattern is all zeros with probability tending to 1, and no network of any size can read it.

**What is checked.**

- Lean proves, for the actual network, that the failure probability is at most the explicit sum of the five terms (thresholdC\_main). The parts are:
  - the deterministic step from the events to exact decoding;
  - Chernoff tail bounds;
  - a lemma on independence;
  - the union bounds for shares and sizes;
  - the false-positive bound;
  - the load bound for the cyclic rule.
- Lean also proves that the network is a Net of depth 2 and width 2n, the model of Theorem A, with at most 12n(2n+1) + 8n·log₂ M bits (netC\_yout, netC\_mem\_nets). The kernel replay accepts all of this, with only the three standard axioms.
- Lean also proves the limit (thresholdC\_limit), with the existence of w and the offsets, and the zero-pattern argument for a < 1 (sparse\_fails).
- A simulation of an earlier variant (random choice of positions, constant-weight inputs, m = 4096) recovered every feature’s positions exactly. Its few decoding failures were all of the kinds the proof rules out. The details are in the repo note.

**Limits.**

- Theorem C alone does not cover the window L = (1 + o(1)) ln m (Theorem D does) or chaining (Theorem E does, with another format). ANDs are the subject of Theorem G (`gates.md`). Densities above (ln m)² are not covered by any of the theorems.
- The constants are large, so the error bound is small only for large m.

## Status and open questions

Theorems A and B are proved on paper and in Lean; the Lean kernel accepts both, using only the three standard axioms (propext, Classical.choice, Quot.sound).

| Item | Status |
| --- | --- |
| Theorem A (threshold readout needs m·log₂ m − 1 bits) | Lean: thresholdA, thresholdA\_bits in Threshold.lean. Holds for every capture rule and every fixed readout map |
| Theorem B (triple construction, L ≥ 13) | Lean: thresholdB in ThresholdB.lean, with mode\_exists and tripleB\_abstract |
| Theorem C (width Θ(√(m log m)) suffices) | Lean: thresholdC\_main (failure probability ≤ explicit sum), netC\_yout and netC\_mem\_nets (the network is a Net with O(n²) bits), thresholdC\_limit (the limit) |
| Signed-code exact-writing bound | Lean: corollary4\_signed in Signed.lean |
| Where | Branch research/signed-codes of superposition-gap |
| Checks | All Lean files rebuilt from scratch; leanchecker replay accepted; no sorry |

**Open questions:**

- Open: ORs and NOTs under threshold readout, stacking for ±1 codes, the smallest depth of a stacked step, and densities above (ln m)².
- Codes with fewer than 13 ones per feature on average are not covered by Theorem B.
- Parked: the exact constant for the counting method, between log₂ m (proved floor) and about 4·log₂ d (proved ceiling) bits per feature, is not settled. It changes the width bound by at most a factor of √2.

Adler and Shavit’s arXiv v3 (Section 3.2) remarks, without proof, that the residual noise is the obstruction to width below √m·log m. Any future version of the superposition paper should cite that remark.
