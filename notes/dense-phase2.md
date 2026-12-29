# Dense ±1 codes, phase 2 — margin, weak/argmax, designed, v=2/2-AND

Date: Dec 28, 2026. Branch `research/dense-sign`. Private research note;
not peer reviewed, not published. Prior hostile review:
`DENSE-HOSTILE.md` / `DENSE-PRIORART.md` (review workspace). This note
settles what phase 2 proves, formalizes, and leaves open. No claim
below should be quoted without its qualifiers.

## 0. Model and quantifiers (every claim carries these)

- `m` features, code length `n`, hidden width `W`, depth `D`, total
  network description `B` bits, `b` bits/parameter. Square model:
  `W = n`, `B = O(b D n^2)`.
- Dense codeword: every entry `+1` or `-1`, no zeros. Random codebook:
  uniform independent codewords. Same code in/out unless stated
  independent. Network may depend on the realized codebook; success
  probability is over the codebook (constant, e.g. at least 1/2).
- Permutation task: input sum of codewords of active set `A`,
  `|A| <= v` (at-most) or `|A| = v` (exactly, stated separately);
  output represents `pi(A)`. 2-AND: `m' ~ m^2/2` pair features.
- Readouts are different tasks: (i) exact codeword, (ii) constant
  normalized margin + separation, (iii) half-weight threshold,
  (iv) argmax, (v) weak fingerprint. Results do not transfer between
  them without proof.
- Design order matters: codebook/labelling fixed before `pi` vs
  designed after `pi` (relabelling trick, fails the next permutation).

## 1. Constant normalized margin — proved (notes), cap lemma in Lean

Statement. Random dense codebook, same code in/out, `pi` with
`m - cycles(pi) = Omega(m)`. Suppose for every `k` the output
`y_k = f(c_k)` satisfies, for a constant `gamma = Omega(1)`,

  `<c_{pi(k)}, y_k> >= gamma * sqrt(n) * ||y_k||`,  `y_k != 0`,

and separation: every non-target `j != pi(k)` has
`<c_j, y_k>` below the decoder threshold (e.g. at most half the
target bound). Then `B = Omega(m n)`; square model `n = Omega(m)`.

Proof (matching exposure). In each cycle of `pi` of length `L`, choose
a matching of cycle edges `k -> pi(k)` with pairwise disjoint sources
and targets; a cycle contributes at least `(L-1)/2` such edges
(`L = 1`: 0; `L = 2`: 1; `L = 3`: 1), total at least
`(m - cycles(pi))/2` edges. Condition on all source codewords of the
matching (distinct, disjoint from targets): each `y_k` is then fixed,
each target codeword is uniform independent, and by Hoeffding
`Pr[<c, y> >= gamma sqrt(n) ||y||] <= exp(-gamma^2 n / 2)`.
Targets are independent, so one fixed network succeeds with
probability at most `exp(-gamma^2 n (m - cycles(pi)) / 4)`.
Union over at most `2^(B+1)` networks of description at most `B`
(prefix accounting; the Lean `Net.size` Kraft cost gives `2^B`
directly) and success probability at least `1/2` force
`B = Omega(gamma^2 (m - cycles(pi)) n)`. Separation is used only to
exclude `y_k = 0` and constant outputs, which satisfy the target
inequality as written without it.

Exactly-2 inputs: same bound. Anchor argument (hostile §1/§2): fix a
moved anchor `i0`; pair equations determine each cycle from one seed
given `c_{i0}, c_{pi(i0)}`; exposure gives `Omega(m - cycles(pi))`
independent steps. At-most-2 inherits the singleton bound. Empty set
is a separate edge (product code, §4).

Depth: impossibility at `W = n = sqrt(m log m)` holds for any
`D = o(sqrt(m / log m))`, since `B = O(b D n^2)`. Rectangular:
`W^2 + n W = Omega(m n)` (fixed dense architecture, biases counted);
at fixed `n = sqrt(m log m)`, `W = Omega(m^{3/4} (log m)^{1/4})`.

Lean status. `formal/SuperGap/DensePhase2.lean`:
`dense_exp_moment`, `dense_cap_count`, `dense_margin_cap_count`
(the per-step Hoeffding cap, exact constants), and
`dense_margin_separation_nonzero`. The matching/union assembly above
is proved in this note, **not** formalized in Lean in phase 2; do not
cite the Lean file as formalizing the full margin theorem.

Why zeros help (correct mechanism). Normalization is by `||c||`:
sparse ternary `||c|| = sqrt(L)`, `L ~ log m`, so an `s = Theta(L)`
fingerprint has constant normalized margin `sqrt(s/L)`. Dense
`||c|| = sqrt(n)`, an `s = O(log m)` fingerprint has margin
`sqrt(s/n) = o(1)`. Storage: sparse codebook entropy is
`Theta(m log^2 m)` (not `m log m`; nonzero count is not bits), dense
is `m n`.

## 2. Weak threshold / argmax — YES for v=1 (fingerprint dictionary)

Correction to the phase-1 hostile note: random-key lookup is **not**
open in this model. The repo's own `dictStage`
(`formal/SuperGap/DictNet.lean`, 14 layers, FKS two-level Toeplitz
parity hashing + table lookup) is an arbitrary-key dictionary: key
length `r` arbitrary, `|K| <= 2^R` keys, explicit width inequalities.
This supersedes "perfect hashing costs depth O(log m)" for this model.

Construction, `v = 1`. Fingerprint coordinates `S`, `|S| = s = C log2 m`,
`C` large: fingerprints distinct and none all-zero w.h.p.
(collision `<= m^(2-C)/2`); empty input key `0...0` not in `K`, output
0 free. `dictStage` with key = input fingerprint, value = target
fingerprint bits, uneven address split: width conditions are
`Theta(sqrt(m log m))` with constant depending on `C`; take square
`n = K sqrt(m log m)`, `K` large. Output scaled fingerprint
(offset/0-1 encoding, since final ReLU layer is nonnegative):
target inner product `>= n/2` w.h.p., non-target max `< n/2` for
`C > 16`. So half-weight threshold **with separation** and argmax
both decode, constant depth (<= 16 with scaling copies), width
`Theta(sqrt(m log m))`, bits `Theta(m log m)` — tight against the
`Omega(m log m)` pi-counting lower bound (distinct pi need distinct
nets; separation/unique argmax is load-bearing, target-only
threshold has no lower bound). Normalized margin `sqrt(s/n) = o(1)`,
output norm `Theta(n/sqrt(log m))`, entries `Theta(n/log m)`: exactly
the norm blowup the strong-margin bound excludes, no contradiction.
Output is not a dense codeword: same-format stacking and exact
expansion remain impossible at target width by section 1 / exact
counting. That, not weak readout, is the defensible NO.

Weak 2-AND: YES at Adler-Shavit width `W = m sqrt(log m)` by the
same dictionary over `m'` pair-sum fingerprint keys (ternary
fingerprint, `2s` bits). Weak `v = 2` permutation at width
`sqrt(m log m)`: **open** — information `Theta(m log m)` both sides,
but pair-key dictionary needs width `Theta(m sqrt(log m))`, and no
pair-separation shortcut or stronger lower bound is known. Do not
claim either direction. Growing `v` breaks constants; `v = O(1)`.

Accounting must be identical for sparse and dense: if the external
decoder's codebook counts, dense entropy `m n` ends the game and
sparse entropy is `Theta(m log^2 m)`; if only network description
`B` counts (Adler-Shavit model), dense weak is `Theta(m log m)`.

## 3. Designed codes, fixed labelling — v=1 yes, geometry price

`a_i` enumerates `{+-1}^k`, `k = log2 m`; `G` an `n x k` random sign
matrix fixed **before** `pi`; `c_i = sign(G a_i + 1/2)` (tie-break
required; Gaussian `G` avoids ties at unbounded bits/entry).
Linear decode `G^T c_i / n` recovers `a_i` exactly w.h.p. when
`n >= C (log m)^2` (signal `Theta(1/sqrt(k))`, noise
`Theta(1/sqrt(n))`); target `n = sqrt(m log m)` satisfies this.
Then ID lookup applies `pi`, then re-encode. Exact `v = 1`
permutation, same format, stacks; each further permutation costs
another `Theta(m log m)` bits and `O(1)` depth (`t` permutations:
depth `Theta(t)`, bits `Theta(t m log m)`; constant total depth
cannot stack unboundedly many arbitrary permutations, by counting).
Total bits `O(m log m)` including `G` (`n k` bits).

Geometry price: neighbours differing in one `a`-bit have inner
product `n (1 - Theta(1/sqrt(log m)))`; gap `Theta(n/sqrt(log m))`.
Half-weight threshold decoder **fails** (neighbours pass
`2<c',c> >= n`); argmax succeeds (gap `>> sqrt(n)` fluctuation);
adapted threshold separates. This codebook is a counterexample to
any unqualified dense claim: randomness/incompressibility of the
codebook (description `Theta(n k) = o(m n)`) is load-bearing.

`v = 2` designed: open. Linear decode recovers `a_i + a_j`, which
does not identify the pair; no constant-depth width-`sqrt(m log m)`
pair decoder + permute + re-encode is given; naive pair table
`Theta(m^2 log m)` bits exceeds budget.

Relabelling trap: output labelling designed after `pi` trivializes
several variants (dense-in to designed-sparse-out, `sign(G c_i)` as
permutation) and fails the next permutation. Fixed-before-`pi`
labelling is the solid claim; dense-in to fixed designed-sparse-out
is the random-key lookup of section 2, YES by `dictStage` at `v = 1`.
Sparse-in to designed dense `sign(G c_i)` is exact only for
identity/relabelled task; permutation needs a sparse exact
permutation first (the Adler–Shavit gap) or accepts constant
Hamming error through `G`.

Mechanism credit: `sign(G.)` is SimHash / sign random projection
(Goemans–Williamson, Charikar), 1-bit compressed sensing
(Boufounos–Baraniuk, Plan–Vershynin), binary embeddings. Not new.

## 4. v=2 and 2-AND

Exact / strong margin, random codes: NO, `B = Omega(m n)` permutation
(exactly-2 anchor argument, §1) and `B = Omega(m' n)`, `m' ~ m^2/2`,
for random dense pair code (independent output code; even identity).
Square model forces code length `n = Omega(m^2)` for 2-AND, not
merely width; at fixed `n = m sqrt(log m)`, width
`W = Omega(m^{3/2} (log m)^{1/4})`. Input code length at
Adler–Shavit 2-AND scale is `n ~ sqrt(m' log m') ~ m sqrt(log m)`
for both in and out; mixing permutation-scale `n` breaks the square
model silently.

Lean status. `dense_pair_exact_count` / `dense_pair_exact_bits`
formalize exact independent pair-code writing: at most `2^B` of
`2^(m' n)` pair codebooks, arbitrary inputs, 0/1 format; success on
half forces `m' n <= B + 1`. Strong-margin pair version follows the
section 1 exposure in notes, not formalized. Weak pair readout:
2-AND YES at Adler-Shavit width, weak v=2 permutation open (sec. 2).

Designed product code `c_i . c_j`: exact from sum `s = c_i + c_j` by
`|s_k| - 1 = c_{i,k} c_{j,k}` (Lean `dense_product_entry`), ReLU
width `2n`, depth 2. Edges, formalized: singleton gives `0`
(`dense_product_singleton`, no pair reported); empty gives `-1`
(`dense_product_empty`, needs activity channel / zero-detection
layer, depth 3); complement `c_j = -c_i` gives zero sum, identical
to empty for any `f` (`dense_product_complement`; random code has
no complementary pairs w.h.p. at this `n`, exact-for-all-codebooks
must exclude complements or add a count channel). Pairwise
incoherence holds (shared-index inner product `= <c_j, c_k>`).
Algebraic relations make the pair codebook compressible (`m n`
bits); arbitrary pair permutation is then a lookup problem, solved
by product structure only for feature-induced permutations, which
reintroduces exact dense permutation. Stacking product output gives
4-AND-type codes, not arbitrary next operations.
`sign(G (c_i . c_j))` uniform incoherence is conjecture-grade here,
not claimed.

Mechanism credit: elementwise product binding is VSA/HDC (Gayler MAP,
Kanerva; Plate HRR, Smolensky TPR ancestors; resonator
factorization is the inverse problem). Not new.

## 5. Prior art update (phase 2 sweep)

No exact prior found for the dense package (random dense codebook,
same code in/out, square model, exact or constant-normalized-margin
permutation at `B = Omega(m n)`), with designed escapes priced in
the same model. Safe wording: "we found no prior treatment of
[exact model]" — never first/novel unqualified. Ingredients, all
prior: Adler–Shavit counting + sparse construction + representation
vs computation gap (arXiv:2409.15318); coherence/compressed-sensing
threshold recovery and margin-vs-threshold distinction (channel
coding); Willshaw/Palm sparse storage optimum, Hopfield dense
capacity; Bloom/cuckoo fingerprints; SimHash/1-bit CS sign codes;
VSA product binding; Yun/Vardi memorization bit-complexity (bits are
the invariant; unlimited precision voids counting). Closest active
neighbor: Ball-and-Box Gaussian threshold (arXiv:2610.11744) —
Gaussian not ±1, gates not permutation, dimension not width+bits,
dictionary free. Gaps: index-level search, no citation-graph
exhaustion, no arXiv full-text grep, 2026-dated sources may drift;
memorization-lemma hypotheses (Yun) are moot for v=1 given
`dictStage`, still relevant if cited for other lookup shapes. Re-run before external use.

## 6. Safe wording (phase 2)

> For a random dense ±1 codebook (no zeros), same code in and out, a
> permutation moving `Omega(m)` features, constant depth and `O(1)`
> bits/parameter in the square model `width = code length = n`: exact
> permutation and threshold permutation with constant normalized
> margin and separation both need `B = Omega(m n)` description bits,
> hence `n = Omega(m)`. Sparse signed (ternary) codes differ: zeros
> shrink `||c||` to `sqrt(L)`, `L ~ log m`, so a short fingerprint
> has constant normalized margin. Weak-margin fingerprint readout
> (half-weight threshold with separation, or argmax, margin
> `sqrt(log m / n)`, large output norm) is achievable at width
> `Theta(sqrt(m log m))`, constant depth, `B = Theta(m log m)` for
> `v = 1` — tight — and weak 2-AND at Adler-Shavit width, via a
> fingerprint dictionary; weak v=2 permutation at permutation width
> is open. The weak output is not a dense codeword, so same-format
> stacking and exact expansion remain impossible at target width. Designed compressible dense codes (`sign(G a)`,
> labelling fixed before the permutation) do exact `v = 1`
> permutation and stacking at target width, with vanishing neighbour
> separation (argmax yes, half-weight threshold no); `v = 2` is
> open. Designed product codes do exact 2-AND (empty/complement
> edges stated); random pair codes need `B = Omega(m^2 n)`
> exact/strong.

Micah relation: "nonzero entries equally +1/-1" is sparse signed,
the ternary case already tried. Dense no-zero random code is worse
for exact/strong; weak `v = 1` readout matches sparse information
cost but does not stack in-format. Do not
present dense as settled in either direction beyond the qualifiers
above. No email/publish from this note.
