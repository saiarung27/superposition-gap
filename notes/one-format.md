# Theorems L, M and N: one format for everything, one layer per step

Status: in Lean (`formal/SuperGap/One*.lean`). Axioms: propext, Classical.choice, Quot.sound. No expert has reviewed it yet.
Experiments: `programs/one_format`, logs in [`programs/one_format/logs/2026-12-26`](../programs/one_format/logs/2026-12-26).
This note settles most of the points that [`one-hidden-layer.md`](one-hidden-layer.md) and [`training.md`](training.md) left open. The last section says what is still open.

## Plain summary

- **One format for every program.** The state of a set of active features is just the *sum* of their vectors. There are no slots. In this one format, one ReLU layer followed by one fixed linear map does every reshuffling, exactly, and every layer of two-input gates: AND, OR, XOR, "a and not b", copy.
- **Any number of steps.** Errors do not add up. T steps cost T layers.
- **How large errors one layer can remove completely** is now known up to logarithms, at width about √m: errors of size about m^(−1/4) yes, much larger ones no.
- **Two layers** per step remove errors of size 1/4 in every number.
- **Practical sizes:** with one active feature 65,536 features need 3,430 ReLU units, with two active features 16,384 features need 9,472.
- **Training** finds such steps too, also with two active features, once the cause of the earlier failures is repaired.
- **GPT-2 small** does not remove errors in any single block the way these steps do.

## Setting

m features, at most v active, v fixed. Every feature j has one *key* K_c(j) in {1, …, P} for each of C blocks. Its vector φ_j has a one at (c, K_c(j)) for every c and zeros elsewhere: d = C·P numbers, C ones.
The state of a set A is Σ_{j∈A} φ_j. A step is x ↦ R·relu(Wx + b). R is the same matrix for all steps; W and b depend on the step.

A *gate layer* gives every output feature two input features and a truth table h with h(0,0) = 0. "Fan-out at most F": every feature is an input of at most F gates.

## Statements

**Theorem L** (`one_layer_per_step`). For all v, F ≥ 1 there is a constant c such that for every m ≥ 1 there is one format with d ≤ c(√m+1)(log₂m+3) numbers, and two fixed maps R₁, R₂ with entries of size at most 2, such that

- for *every* sequence of reshufflings there are weights of size at most 2/C with which the state after every step is **exactly** the sum of the vectors of the moved features, for every set of at most v features (2v·d units per layer);
- for *every* sequence of gate layers with fan-out at most F there are weights of size at most 6/C with which the state after every step is within C/96 (sum of the absolute differences) of the sum of the vectors of the gates that fire, whenever at most v features are active at every stage (96·d units per layer). A scalar product with φ_k and one threshold then tells whether k is active.

In both cases an error of size up to 1/(c(√m+1)) may be added to every number before every step. It changes no later state at all.

**Theorem M, errors** (`one_layer_rotated`, `two_layers_per_step`).
(a) Multiply the state by a matrix with entries ±1 and orthogonal rows. In this format, with vectors whose entries have size at most 1, Theorem L holds with errors up to 1/(c√((√m+1)(log₂m+3))), which is about m^(−1/4), and with fewer than 2d numbers after rounding d up to a power of 2.
(b) With one more layer per step, which rounds every number (2(v+16) units for each), errors up to **1/4** in every number are allowed, for all gate layers.

**Theorem N, the limit** (`exact_removal_bound`, `exact_removal_count`). Take any format with d ≤ m numbers of size at most 1 and any fixed map R. If for every permutation of m ≥ 8 features one layer of n ReLU units, followed by R, maps every φ_j with any error of size at most ε ≤ 1 in every number to exactly φ_π(j), then

    n ≥ ε² m / (28 ln(2m)).

The weights may be any real numbers. The counting form bounds the number of permutations that can be reached, so it also covers "for half of all permutations".

*Together:* at width about √m·log m, one layer can remove errors up to about m^(−1/4) completely and, up to a factor of about (log m)^(3/2), not more. Errors of constant size need about m/log m units in one layer, so almost no superposition is left, but only one more layer at small width.

## Proof ideas

1. **Keys that hardly collide** (`exists_good_keys`). Random keys have two properties: every set of up to s ≈ √m features shares only a fraction 1/D of its keys, and no key is used by more than about √m features. This is an expander graph.
2. **A certificate for every set** (`exists_cert`). For *every* set X of up to about √m features there are weights w of size at most 2/C with Σ_c w(c, K_c(j)) = 1 for j in X and at most 2/q in size for every other feature. Enlarge X a little until no outside feature shares many keys with it. In what results, some feature has many keys of its own; set those last, and go on by induction.
3. **One output number.** The features that are sent to a feature with key p form such a set X_p. So one weighted sum of the state counts the active members of X_p up to a small error, and pairs of ReLUs, 2relu(y+¾) − 2relu(y+¼), round it. This holds for every permutation, because step 2 holds for every set.
4. **Gates.** Count the first inputs and the second inputs of the gates with key p and the same truth table, and take N = first + 2·second. A staircase of N gives the output. This is right wherever at most one touched gate has key p. The other places are few, by step 1, so the error is small in total, and the next step does not see it, because its weights are small.
5. **Rotation.** An error of size ε in all rotated numbers has length at most ε in the old ones, in place of ε√d. Certificates have length about m^(1/4).
6. **The limit.** If the output is constant on a box around every φ_j, then units that switch inside a box cancel each other everywhere (`exists_core`). The remaining units keep a distance of at least ε times the sum of their weights from every box. Such a unit can be described by about ln(2m)/ε² sampled coordinates, so there are few patterns of on and off. For a given pattern the output depends on n numbers only, linearly. Counting permutations gives the bound.

## Practical sizes

The constants of the proof are astronomically large. `sizes.c` looks for the weights directly. It then rounds them to whole numbers over 4096 and checks the certificate for every feature in whole numbers, which proves the step right for **every** set of at most v features. One random reshuffling for each row.

| active | features m | ReLU units | units / m |
|---|---|---|---|
| 1 | 1,024 | 304 | 0.30 |
| 1 | 4,096 | 680 | 0.17 |
| 1 | 16,384 | 1,520 | 0.09 |
| 1 | 65,536 | 3,430 | 0.05 |
| 2 | 1,024 | 1,520 | 1.48 |
| 2 | 4,096 | 3,792 | 0.93 |
| 2 | 16,384 | 9,472 | 0.58 |

So with two active features the break-even point is near 4,000 features. For three active features a short search found no weights at the two sizes tried (m = 16,384 with 21,600 units and m = 65,536 with 43,200).

Long programs, from the real floating-point state: 1,000 reshufflings (m = 1,024, 512 units, one active) with errors up to 0 and 0.01 in every number: 200,000 states each, none wrong, every state exact; at 0.03 two states were wrong.
100 layers of random AND / OR / XOR / "a and not b" / copy gates (m = 512, two active): 29,410 states, none wrong, and the distance to the exact state stayed below 0.09·C. **This gate network has 27,648 units, far more than features.** It tests the mechanism, not the size. How large m must be for gates to pay was not found.

## Training with two active features: why it failed, and the repair

[`training.md`](training.md) reported that with two active features nothing lasts. Each suspected cause was tested alone (m = 256, `train_two.py`).

| Suspected cause | Test | Result (a state counts as right only if every number is right) |
|---|---|---|
| The size is impossible | search for exact weights | no: they exist |
| Units that are never on (573 of 1,024) | start units on the data | true, but not enough: 97% of the pairs right after one step in place of 68%, 4% after ten |
| The chain meets errors that training never showed | train on the network's own errors | learned format: 11% of the pairs right after 30 steps in place of 3%; given format: nothing is learned, because a chain that is lost gives contradictory examples |
| Only random errors were trained, but the worst directions grow by up to 1.57 per step | train on the worst direction | true, but not enough: 51% of the pairs right after 30 steps in place of 1%, none after 100 |
| Rare cases do not count in an average | train on the worst of 4,096 cases | hardly any effect: 8% after ten steps in place of 4% |
| The units of a pair have different weights, so slopes do not cancel | share the weights | it stops the explosion (errors stay at most 2 in place of 10,000 and more), but alone the step is not learned |
| A flat step gives no gradient | pass the gradient straight through | not learned either |
| **Same cause** | train the sum *before* the flat step, with a tolerance | **repaired** |

The logs are `training_before`, `training_causes`, `training_traced`, `training_free` and `training_after`. All but the last are for one seed.

The root cause is a conflict: a step removes errors only if it is flat around the right answers, and on flat ground gradient descent learns nothing. Passing the gradient straight through the flat step does not help either, because the flat output hides how far off the sum is. In the proof one solves for the sum directly, and training can do the same.

With this repair all six runs (three seeds each at 256 and 512 numbers) give **1,000 steps without any error**, for one and two active features, and the trained weights pass the certificate for every pair. With errors up to 0.02 added to every number before every step the chain holds as well.
By the same method, from random starting weights, `sizes.c` trains a step for 16,384 features with 11,200 units, exact for every pair. An earlier attempt with random batches failed at this size: each feature had been shown only about 140 times.

*What this does not show:* the zero-one format, the fixed map R and the shared weights are given, not learned. Networks that learn their own format still lose pairs before step 100. So training can find the weights of such steps. Whether ordinary training finds the whole design by itself is not known.

## GPT-2 small

`gpt2_errors.py` adds an error at one position before a block and measures it behind the block, relative to the spread of the states there (16 texts of 40 tokens, sampled from the model itself).

- **Random errors** shrink by about 11% to 23% per block in blocks 2 to 10 (more in blocks 1 and 11). The factor is the same for errors of 1% and of 100% of the spread, so this is not cleaning, which would treat small errors differently from large ones.
- **Errors towards another real state** hardly shrink in a single block: factors 0.94 to 1.13 for sizes up to 30%.
- Over many blocks there is an effect: a 1% error towards another state, put in before block 1, arrives at the end with 0.29 of its relative size, a 100% error with 0.83. This fits the stable regions that others report (arXiv:2409.17113, arXiv:2606.24964).

So GPT-2 small has no block that removes errors as the steps here do; whatever correction there is, is weak and spread over many blocks. This is one small model. It does not say whether the model computes in superposition.

## What is still open

- **Errors that are only made smaller.** Theorem N is about removing errors *completely*. Whether one layer of width about √m can keep errors of constant size bounded without removing them completely is not excluded.
- **Plain NOT.** Every gate gives 0 on (0,0). The NOT of a rare feature is almost always on, so at most v active features would be violated. "a and not b" is covered.
- **Fan-out.** The constants grow with F, as a power of v·F. Unlimited fan-out has only the 24 layers of Theorem G.
- **Logarithms.** The width is a factor of about √(log m) above √(m log m).
- **Practical size for gates and for three or more active features.**
- **Learned formats and large language models**, see above.

## Relation to earlier work

- Hänni, Mendel, Vaintrob and Chan (arXiv:2408.05451) run deep sparse circuits in superposition with separate error-correction layers, at width about m^(2/3). Adler and Shavit (arXiv:2409.15318) reach O(√m·log m) neurons with constant depth per stage, and prove the lower bound √(m log m) under bounded description length.
- Li and others (arXiv:2610.11744) find exact dimensions for one threshold layer that reads a random format. Each gate has its own unit there, and long compositions and designed formats are left open.
- Expander graphs for sparse signals: Berinde, Gilbert, Indyk, Karloff and Strauss (arXiv:0804.4666). Step 2 is a relative of the certificates used there and in compressed sensing.
- Robust memorization: Kim, Moon and Yun (arXiv:2510.24643) prove that a width of ρ²·min(N, d) is needed. That is at most the input dimension d. Theorem N goes beyond d, because one map R must serve all permutations.

New here, as far as I know: one format in which every program runs with one ReLU layer and a fixed map per step at this width, without slots; the pair of Theorems M (a) and N; and the check in Lean. I found no earlier statement of these. That is the result of a search, not a proof that none exists.
