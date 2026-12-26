# Theorems I and J: most permutations fail in one layer, and AND gates need only two

Status: in Lean (`formal/SuperGap/Typical*.lean`, `And*.lean`). Axioms: propext, Classical.choice, Quot.sound. No expert has reviewed it yet.
These theorems close three gaps that [`depth.md`](depth.md) left open: typical permutations, noisy and changing formats, and AND gates. What stays
open is listed at the end.

## Plain summary

- **Theorem I.** Theorem H says that for every format *some* permutation cannot be done by one layer at width O(√(m log m)). In fact *almost all* permutations
  cannot, if every neuron takes a bounded number of values. This is so for any real weights. Noise in the state does not help. Formats that change from step to step do not help
  in long stacks either.
- **Theorem J.** A layer of AND gates takes two network layers, like a layer that only moves features. Theorem G used 24.

## Setting

m features, n neurons, one feature active. A format is an injective map φ from features to integer states, φ(j) ∈ ℤⁿ. It has *range K* if at every neuron any two of its
values differ by at most K. So a neuron with b bits has K < 2^b. For a permutation π and formats φ, ψ:

- **Exact step**: φ(j) ↦ ψ(π(j)) for all j, by one layer σ_i(Σ_p W_ip x_p + b_i) with real weights and monotone σ_i.
- **Noisy step**: random noise η, of any distribution that does not depend on j, is added to φ(j). For every j and every neuron i the output is within 1/2 of ψ(π(j))_i
  with probability more than 1/2. Exact steps are the case η = 0.

## Theorem I

**(a)** (`fraction_le`) Let φ have range K ≤ m and let m ≥ 120¹⁰. Let δ be the fraction of all permutations that have a one-layer step from φ to φ, exact or noisy.
Then δ < 2m^(−1/8) or

  **δ · m (ln m)² ≤ 256 (ln(2K+1) + 3)² n².**

So if half of all permutations can be done, n ≥ c·√m·log m / (b + 1) for neurons with b bits.

**(b)** (`most_permutations_fail`) For all C, K, ε > 0 and all large m: at width n ≤ C√(m log₂ m) fewer than a fraction ε of all permutations have a one-layer step, exact or noisy.

**(c)** (`chain`, `changing_formats`) Fix formats φ_0, …, φ_T of range K in advance, not necessarily equal. Suppose for every t < T a fraction δ of all permutations has a one-layer step from φ_t to
φ_(t+1). At width C√(m log₂ m) and for large m, then T ≤ ln m / ln ln m. So a stack that is longer cannot have one layer in every step.

### Proof

**1. Chow's theorem** (`cut_inj`). Call a set X of features *cut* if some linear form w has w·φ(j) > w·φ(k) for all j ∈ X, k ∉ X. If X is cut, |X| = |Y| and Σ_X φ = Σ_Y φ, then
X = Y: otherwise Σ_(X∖Y) w·φ = Σ_(Y∖X) w·φ, with equally many terms on both sides, but every term on the left is larger than every term on the right. This is Chow's theorem (1961) on threshold functions.

**2. A step cuts sets** (`Exact.ord`, `Noisy.ord`, `Ord.cut_up`, `Ord.cut_lo`). Let T = {j : ψ_i(j) > c} and X = π⁻¹(T). Then X is cut on φ by row i of the weights. For exact steps this is monotonicity.
For noisy steps let j ∈ X, k ∉ X and suppose w·φ(j) ≤ w·φ(k). Then for every value of the noise the output for j is at most the output for k. But the targets differ by at least 1, so "j is within 1/2" and
"k is within 1/2" exclude each other, and two events of probability more than 1/2 cannot do so. The same holds for {ψ_i < c} with −w.

**3. Mass.** Let c_i be a median of φ_i, a_φ(j) the number of neurons with φ_i(j) ≠ c_i, and mass(φ) = Σ_j a_φ(j).

**4. Few sums** (`count_le`). Take any family of cut sets X of one size with Σ_(j∈X) a_φ(j) ≤ M. By step 1 they have different vectors s = Σ_X (φ − c). Let N_i be the number of j ∈ X with φ_i(j) ≠ c_i. Then
|s_i| ≤ K N_i and Σ N_i ≤ M. For y > 0 and t = y/(1+y) the number of such vectors is at most

  t^(−M) · (Σ_a (2Ka+1) t^a)^n ≤ (1 + 1/y)^M · ((1+y)(1+2Ky))^n.

With y = √(M/n)/(2K+1) if M ≤ n and y = √(M/n) if M > n this is at most exp(L√(nM)), L = ln(2K+1) + 3.

**5. One threshold set** (`unit_bound`). Let P be the good permutations, |P| ≥ δ·m!, and |T| = d ≥ 1. The average of Σ_(j∈X) a_φ(j) over all π is d·mass(φ)/m. By Markov, for at least (δ/2)·m! of the π ∈ P it is at most
M = 2d·mass(φ)/(δm). Each X comes from d!(m−d)! permutations, so there are at least (δ/2)·C(m,d) such X. By step 4

  ln(δ/2) + ln C(m,d) ≤ L √(2nd·mass(φ)/(δm)).

**6. Small sets** (`unit_crude`, `price`). Without Markov, |s_i| ≤ Km gives δ·C(m,d) ≤ (2Km+1)^n. As d ≤ m/2, C(m,d) ≥ (m/d)^d ≥ 2^d. For n ≤ m^(3/5) and δ ≥ 2m^(−1/8) this forces d ≤ m^(3/4), so
ln C(m,d) ≥ d·Λ with Λ = (ln m)/4, and ln(2/δ) ≤ Λ/2.

**7. Sum over the neurons** (`mass_step`). Steps 5 and 6 give d·Λ/2 ≤ L√(2nd·mass(φ)/(δm)), that is δmΛ²·d ≤ 8L²n·mass(φ). Add this over the 2n sets above and below the medians of ψ. Their sizes add up to mass(ψ):

  **δ m Λ² · mass(ψ) ≤ 16 L² n² · mass(φ).**

**8. End.** (a): take ψ = φ. The mass is positive and cancels. (For n > m^(3/5) the claim is trivial.) (b) follows, since n² ≤ C² m log₂ m. (c): each step divides the mass by at least a constant times ln m. At the start it is at most nm. At the
end it is at least m − 1, since at most one feature sits at all medians. ∎

## Theorem J

**Statement** (`and_two_layers`). Fix v ≥ 1 active features, fan-in r + 1 and F ≥ 1. There are C and s such that in the setting of Theorem E (same random codes and densities), with probability at least 1 − η over the code and for
large m, there is n ≤ C√(m log₂ m) with the following property. The state is a function of an assignment of the active features to slots. Every set of at most v features has such an assignment. A fixed linear map
of the state is read correctly by the threshold rule. For every list of layers of AND gates, as in Theorem G, in which no feature is the first input of more than F gates of a layer, one network with **two layers for each layer of gates**,
weights at most 4 and at most 24n² bits for each, applies them all, without error, whenever at most v features are active at every stage.

A copy is the gate with all inputs equal, so permutations are the case F = 1.

### Proof

*State.* Q = v^(r+1)·F slots, a constant. A slot with feature j holds the one-hot digits of j as in `depth.md`, for every bit θ of the digits one neuron for "θ = 0" and one for "θ = 1", and one neuron for "taken".

*Output slots.* An output slot is σ = (t_0, …, t_r, c) with t_i ∈ [v] and c ∈ [F]. For every pattern o of at most v taken slots fix an injective list rk_o of v slots that contains o. Gate k with inputs (j_0, …, j_r) goes to the slot σ in which rk_o(t_i) is
the slot that holds j_i and k is number c among the gates with first input j_0. So every active gate has exactly one slot, and different active gates have different slots (`out_spec`).

*Layer 1* (`mi_eq`). For every σ, every pattern o, every second address digit β and every table entry κ there is one neuron. It is an AND of literals, that is one ReLU:
the taken slots are exactly o (weights +1 on o, −1 elsewhere, bias −|o|); the slot rk_o(t_0) holds some j_0 with second digit β, and the table T_κ has a 1 at j_0. The entries κ are

- "gate number c with first input j_0 exists";
- "it exists and bit θ of its output k is b";
- "it exists and bit θ of its input number i is b", and in this case also: the neuron "θ = b" of slot rk_o(t_i) is off. This is a *mark*: input i is not what the slot holds.

*Layer 2* (`sta_out`). The neuron for content x of slot σ adds 1 for "the gate exists", adds the matching bits of k among the bits supp(x) that decide x, subtracts all marks and subtracts |supp(x)|. If the gate exists, there is no mark and all bits match,
this is 1. In all other cases it is at most 0. There is no mark exactly if every input is where it should be, since different features differ in some bit.

*Width.* Q·2^Q·q·(1 + 2Θ(r+1)) neurons in the middle with Θ = (s+2)l bits, l = O(log m), and Q((s+2)D + 2Θ + 1) in the state. With D = O(√(m log m)) and q = O(√(m/log m)) both are O(√(m log m)). ∎

## What is still not covered

- **Exact return is what costs a layer.** Theorem I asks that every neuron comes back to its value (up to noise that is cleaned). If a step only has to give a vector that is *nearest* to the right one, one linear map is enough for a random
  permutation at width of order √(m log m): Barnfield, Kim, Nichani, Lee and Lu (arXiv:2605.05189) prove a sharp threshold d² = 2 m ln m for random Gaussian codes. Such an output is not in the format, and the next step cannot start from it as it stands.
- **One hidden layer with a free linear map after it** (W₂σ(W₁x + b), as in one block of a residual network) is not covered by the lower bounds. One such block per step *is* enough for almost every permutation,
  and for every list of fewer than 5m permutations if the format may depend on the list: Theorem K, [`one-hidden-layer.md`](one-hidden-layer.md).
- **Neurons with very many values.** (a) gives nothing useful once b, the number of bits of a neuron, is of order √(log m). For unlimited precision only Theorem H is known: some permutation fails.
- **Noise that depends on the feature** is a change of format that is not known in advance, and is not covered, except when it can also be zero.
- **Average depth.** (c) says that not all steps of a long stack can have one layer if every state has bounded range. If only a linear image of the layer has to be in the format, one layer per step is enough on average (Theorem K).
- **Slots.** The state of Theorem J depends on the slots in which the active features sit, not only on the set. The reading depends only on the set.
- **Gates.** In Theorem J a feature may be the first input of at most F gates of a layer, with F fixed. Theorem G has no such limit. NOT and OR are not covered.
- **Constants.** The constant of Theorem J is astronomically large (about 2^Q). The network of `programs/depth/and_layer.py`, for v = 2 and F = 1, is wider than m up to m = 4096 and narrower at m = 16384.
- **Trained networks.** The constructions are lookup tables. They show what is possible, not what training finds.

## Experiments (`programs/depth`)

- `and_layer.py` builds the two integer matrices of Theorem J (fan-in 2, v = 2, F = 1, weights 0 and ±1) and runs six random layers of ANDs and copies in a row, for m = 1,000, 4,096, 16,384 and 65,536. All state neurons and all active sets were
  right in all 10,800 checks; AND gates fired 269 times. At m = 65,536 the widest layer has 29,304 neurons.
- `trained.py` (toy, m = 256, one active feature): learns a format together with four permutations, freezes it, trains steps for four fresh permutations and applies them in a row. Share of features that end
  nearest to the right format vector, mean of two seeds, chance is 0.4%:

  | n | 1 layer: 1 step | 2 steps | 3 steps | 2 layers: 1 step | 2 steps | 3 steps |
  |---|---|---|---|---|---|---|
  | 24 | 12% | 1% | 0% | 58% | 2% | 0% |
  | 32 | 30% | 1% | 0% | 93% | 8% | 1% |
  | 48 | 57% | 4% | 1% | 97% | 47% | 9% |
  | 64 | 70% | 12% | 1% | 98% | 63% | 24% |
  | 96 | 83% | 36% | 6% | 100% | 84% | 52% |
  | 128 | 92% | 52% | 13% | 100% | 97% | 79% |

  Two layers do better at every width, and also with fewer weights in total (two layers at n = 64 against one at n = 96). But **no trained network survives ten steps**: all are at chance. Training did not find a step that
  cleans its state, although exact two-layer steps exist for wide enough n. With a weaker pull to the exact format and less noise (`trained_results_weak_pull.csv`: weight 1 for 10, noise 0.1 for 0.3, 3,000 training steps for 6,000) two layers were better
  for n ≤ 48, and one layer was as good or slightly better for n ≥ 96. One size of m, two seeds, one optimiser: this is a hint, not a result about trained networks.

## Relation to earlier work

Chow (1961) proved step 1, and it is the standard way to count threshold functions. That sparse codes let one layer of n threshold units store of order n²/(log n)² pattern pairs is classical (Willshaw, Buneman and Longuet-Higgins 1969; Palm 1980; Amari
1989); (a) says that for fixed codes with a bounded number of values no code and no choice of weights does better by more than a constant factor, for typical pairings. Guo, Hardikar, Dennis, Patil and Shabahang, and a December 2026 preprint on Hebbian linear attention,
study fixed keys and values that must work for *every* binding, with nearest-vector reading. I found no earlier statement of (a), (b), (c) or of Theorem J. That is the result of a search, not a proof that none exists.
