# Theorem K: one layer per step, if a linear map may follow the activation

Status: in Lean (`formal/SuperGap/Res*.lean`). Axioms: propext, Classical.choice, Quot.sound. No expert has reviewed it yet.
It answers a question that [`depth-gaps.md`](depth-gaps.md) left open, and it **limits Theorem H**.

## Plain summary

- Theorem H says that a step needs two ReLU layers. That is right if the features must be back in the *same format directly after the activation* of every step.
- Real networks do not work under that rule. In a transformer or residual block, a linear map follows the activation. With a linear map allowed,
  **one ReLU layer per step is enough**, at width O(√m): for almost every list of reshufflings in one format, and for *every* list of fewer than 5m reshufflings
  if the format may be chosen for that list.
- So a program of T steps runs on an ordinary ReLU network with T layers, not 2T. "Exactly two layers per step" is a statement about the fixed format, not about the depth of a whole network.
- The same holds for layers of AND gates, with a width that grows with the number F of gates that share their first input.
- The price is precision. The state itself is made of zeros and ones, but the weights go up to about m. Errors in the state are removed completely by the next step, but only if they are tiny: about m^(−3/2) for reshufflings.

## Setting

m features, at most v active, v fixed. P is the smallest whole number with P² ≥ m, so P² ≤ 2m. Every feature j has two *keys* K₀(j), K₁(j) in {1, …, P}, which together determine j.
The active features sit in Q = v^(r+1) slots (Q = v for reshufflings). The *state* S(g) of a slot assignment g holds, for every slot, the two one-hot vectors of the keys of its feature, or zeros if
the slot is empty: 2PQ numbers in {0, 1}. Feature j is active exactly if for some slot both numbers for j are 1.

A step is x ↦ R · relu(Bx + c). R is the *same* matrix for all steps, with entries 0, 1, −2. The input of the network is a vector E(g) in which every number is zero or a copy of a number of the state, with R·E(g) = S(g). So nothing is computed in advance (`Format.Ok`).

## Statements

**(a) Reshufflings, one format** (`one_hidden_perm`). For all v ≥ 1, m ≥ 1 and T there is one format with n = 60·v·2^v·P ReLU units per layer such that

- for all but a fraction T/(5m) of all lists of T permutations there is a ReLU network with **T layers** of n units and integer weights of size at most 2(v+6)m that applies the list to every set of at most v active
  features: R times its last layer is exactly the state of the moved features;
- for *every* list of T permutations there is such a network with 2T layers.

**(b) Reshufflings, any list** (`any_list`). For every list of T < 5m permutations there is a format with n = 516·v·2^v·P units, of the same kind, in which **T layers** are enough for this list. Only the keys depend on the list.

**(c) AND gates** (`one_hidden`). Take T layers of AND gates with fan-in r + 1 in which every feature is the first input of at most F gates of a layer. Rename the outputs of each layer by a random permutation. For all but a
fraction T/(5m) of the choices the stack runs on **T layers** of n = 60·Q·2^Q·F·P units, with weights at most (Q+6)(2m)^(r+1), whenever at most v features are active at every stage.

**(d) AND gates, any list** (`any_list_and`). For every fixed list of T such layers with F·T < 5m there is a format with n = 516·Q·2^Q·F·P units in which the list runs on **T layers**, with the same bound on the weights. Nothing is random here
except in the proof that the format exists.

**(e) Noise** (`clean_step`, `clean_stack`). With four ReLUs in place of three (16·Q·2^Q·κ·P units), and with real numbers in place of integers: if before every step an error of size at most
ε = 1/(24·Q·P·P^(2r+2)) is added to every number of the state, the state after every step is still *exact*. The errors may be chosen in any way, and they do not add up. This holds for any list of good layers.

**(f) Size** (`size_le`). A network with weights at most W has at most T·n(n+1)·(3 + 2 log₂ W) bits. That is O(T·m log m) here, the same order as the log₂(m!) bits that it takes to write down one permutation.

## Proof

**1. One output coordinate.** Look at one coordinate p of the new state, for example "the first key of the new feature is a". Let X_p be the features that are sent to a feature with this key. |X_p| ≤ P. The
coordinate must be 1 on X_p and 0 elsewhere.

**2. Tables** (`exists_T`). Suppose X_p is shared out among κ tables, each of which gives, for every value of *one* of the two keys, at most one member of X_p. For a table T keyed by the first key: feature j is in it
exactly if y = code(j) − code(T(K₀(j))) is 0. (If T has no entry, put a number larger than all codes.) code(j) = K₀(j)·P + K₁(j) is a linear function of the one-hot state, and so is code(T(K₀(j))), whatever the table is.
So y is a *linear* function of the state, and it is an integer.

**3. Three ReLUs** (`tent`). relu(y+1) − 2 relu(y) + relu(y−1) is 1 if y = 0 and 0 for every other integer y. The sum over the 2κ tables is the coordinate. That is 6κ units for each of the 2P coordinates of a slot, and the sum with weights 1, −2, 1 is the map R.

**4. When the tables exist** (`exists_T`). By Hall's marriage theorem they exist if for every set A of keys at most κ|A| members of X_p have both keys in A. Call the step *good* then.

**5. Almost every permutation is good** (`spread_prob`, `good_rel`). For |A| = t at most t²/4 features have both keys in A. The chance that more than κt of them are sent into the P features with key p is at most C(t²/4, κt)·(P/m)^(κt) ≤ (e·z/κ)^(κt)
with z = t/2P, and there are C(2P, t) ≤ (e/z)^t sets A. With κ = 5 the sum over all t and all 2P coordinates is at most 1/(5m).

**6. Every fixed list has a good format** (`good_ren`). Rename the features by a random ρ before the keys are read. Now j and π(j) are both random, but they depend on each other. Features with π(j) = j that are in the way number at most |A|, because their second key is in A too.
Among the others, a third can be chosen so that no chosen feature is sent to a chosen one (`exists_indep`). For these the 2s values of ρ are free, and a count as in step 5, now over all sets of s features, gives κ = 43 and again a failure chance of at most 1/(5m). With fewer than 5m permutations some ρ is good for all.
For AND gates (`exists_perms`, `good_of_perms`): the map from outputs to first inputs is covered by F permutations. If all of them are good with κ = 43, the layer is good with κ = 43F.

**7. Several slots and AND gates** (`hidden_step`). For each pattern o of taken slots there is a copy of the units, switched off by a large negative number unless o is the true pattern. The code of an input list (j₀, …, j_r) is Σ P^(2i)·code(j_i), and the table is
keyed by a key of j₀. Output slots are numbered by the positions of the inputs, so two different active gates never share a slot.

**8. Noise** (`flat_eq`, `clean_step`). 2 relu(y+¾) − 2 relu(y+¼) − 2 relu(y−¼) + 2 relu(y−¾) is 1 for |y| ≤ ¼ and 0 if y is within ¼ of any other integer. The 2PQ input weights of a unit are at most 3P^(2r+2), so errors of size ε move y by at most ¼.

**9. Stacking** (`good_stack`, `clean_stack`). B_(t+1)·R is one weight matrix, so T steps are T ReLU layers followed by R. ∎

## How this fits with Theorems H and I

There is no contradiction. H and I are about the vector *after the activation*: it has to come back to one fixed format (H), or to formats of bounded range fixed in advance (I). Here only R times that vector comes back.
The vector itself takes values up to about m and differs from layer to layer, since it depends on the tables. What stays true: with the format fixed after every activation, two layers are needed, for some permutations (H) and, with bounded states, for almost all (I).

## Not covered

**Update:** most of these points are settled by Theorems L, M and N in [`one-format.md`](one-format.md): one format for all permutations, OR, XOR and "a and not b", no slots, and how large errors one layer can remove completely.

- **Noise of useful size.** (e) allows errors of about m^(−3/2) for reshufflings and less for AND gates. Theorem J's network, with weights at most 4 and two layers per step, is far more robust. Whether one layer and a linear map can also remove errors of
  constant size at width √m up to logarithms is open.
- **One format for all permutations.** (a) leaves out a fraction T/(5m). In this format some permutations do have no tables, for example if X_p fills a small square of keys. Whether another format does every permutation in one layer is open.
- **AND gates with unbounded F.** The width grows in proportion to F. Theorem G has no such limit, but uses 24 layers.
- **NOT and OR** are not covered.
- **Slots.** As in Theorem J, the state depends on the slots of the active features. The reading depends only on the set.
- **Constants.** For v = 1, 60·v·2^v·P is less than m only once m is above about 14,400. The tables of the experiment need fewer units.

## Experiments (`programs/depth`)

- `one_hidden.py` builds the network of the proof with exact integers and runs up to 20 steps in a row. Reshufflings for m from 1,000 to 1,048,576 with one active feature and up to 65,536 with two; "hard" reshufflings that send small squares of keys into single keys;
  random layers of AND gates and copies for m from 400 to 16,384. **No state error in any run.** κ = 2 tables were enough in place of the 5 and 43 of the proof: 24P ReLU units for one active feature, 24,576 units for m = 1,048,576. For m up to 16,384 the network was also run
  as a plain ReLU network with one layer per step (AND gates: m = 400 only).
- The hard reshufflings show the limit of (a): in the given format no tables exist even with κ = 4 for m = 16,384 and 65,536. After a random renaming of the features κ = 2 is enough, as (b) says.
- `one_hidden_noise.py` adds errors to the state before every step. At the size ε of (e) all states stay exact. At 10ε up to 5% of the states are wrong, at 100ε nearly all of them for reshufflings. So (e) is not far from what this network can take.

Whether training finds such steps is a different question: see [`training.md`](training.md).

## Relation to earlier work

Storing arbitrary pairs in one hidden layer followed by a linear map is known. Dugan, Garcia, Junkins, Liu, Zinsley, Eyuboglu, Rudra and Ré (arXiv:2512.00207) build such MLPs with O(m log m) parameters, for two-hot keys also with the optimal number of bits.
There the output is read by its *largest score*: it is a short code of about log m numbers, spread out by a fixed matrix. A code of that kind has too low a rank to serve as the key of a next step at the same width, and an exact output in d dimensions costs
O(d·m) parameters in their construction. Nichani, Lee and Bietti (arXiv:2412.06538) and Bubeck, Eldan, Lee and Mikulincer (2020) are earlier constructions of this type. New here, as far as I know: the output is *exactly* the format of the input at width O(√m), so that steps can be stacked with one
layer each; the version for AND gates; the version for every list; and the check in Lean. I found no earlier statement of these. That is the result of a search, not a proof that none exists.
