# What training finds: toy networks

Status: experiments, not proofs. Logs: [`programs/depth/logs/2026-12-26-theorem-K`](../programs/depth/logs/2026-12-26-theorem-K). This note replaces the paragraph on trained networks in an earlier version of [`depth-gaps.md`](depth-gaps.md), which was wrong (see "Correction").

## Plain summary

- With one active feature, training finds a **self-cleaning two-layer step**: at large enough width the chain runs for 100 steps without a loss of features, also with fewer neurons than features.
- In the same set-up, one ReLU layer, and one ReLU layer followed by a linear map, learn single steps well, but the errors grow from step to step and the chain breaks down.
- Theorem K says that a good step of the last kind *exists*. Training did not find one that lasts at m = 1,024, even with as many units as the exact construction needs.
- With two active features no kind of step lasted for 100 steps, and two layers were not better than one.

**Update:** the last point is traced to its cause and repaired, with the format given, in [`one-format.md`](one-format.md). A language model (GPT-2 small) is tested there too.

## Set-up

m features, a learned format of n numbers for each, trained together with four permutations. Then the format is frozen and only the weights of a step are trained, for two random permutations (the format was co-trained with permutations; only the steps are fresh, unseen-permutation generalisation was not tested), with noise of size 0.3 on the input (format vectors have size 1) and a penalty on the distance to
the exact format. Then the two steps are applied in random order, 100 in a row, from a clean start and without repair. Kinds of step:

- **one**: x ↦ relu(Wx + b)
- **map**: x ↦ A·relu(Bx + c) + d, with n ReLU units, as in an MLP block
- **two**: x ↦ relu(W₂ relu(W₁x + b₁) + b₂)

"map" and "two" have the same number of weights at the same n, "one" has half as many.

## Result 1: how long the chain lasts

Percentage of features that are read correctly after 1 / 10 / 100 steps, one active feature. Mean of three seeds for m = 64 and 128, two for m = 256.

| m | n | one | map | two |
|---|---|---|---|---|
| 64 | 32 | 100 / 2 / 2 | 100 / 1 / 1 | 100 / 54 / 2 |
| 64 | 48 | 100 / 2 / 2 | 100 / 31 / 2 | **100 / 100 / 100** |
| 64 | 64 | 100 / 96 / 2 | 100 / 100 / 2 | **100 / 100 / 100** |
| 64 | 96 | 100 / 100 / 2 | 100 / 100 / 2 | **100 / 100 / 100** |
| 128 | 45 | 99 / 1 / 1 | 100 / 1 / 1 | 100 / 6 / 1 |
| 128 | 68 | 100 / 1 / 1 | 100 / 0 / 1 | 100 / 99 / 52 |
| 128 | 91 | 100 / 1 / 1 | 100 / 29 / 1 | **100 / 100 / 100** |
| 128 | 136 | 100 / 100 / 1 | 100 / 100 / 1 | **100 / 100 / 100** |
| 256 | 64 | 98 / 0 / 0 | 100 / 0 / 0 | 100 / 1 / 0 |
| 256 | 96 | 100 / 0 / 0 | 100 / 0 / 0 | 100 / 54 / 0 |
| 256 | 128 | 100 / 0 / 0 | 100 / 0 / 0 | 100 / 100 / 86 |
| 256 | 192 | 100 / 0 / 0 | 100 / 76 / 0 | **100 / 100 / 100** |

Smaller n are in the tables; there every kind fails within ten steps. The smallest tested widths at which "two" lasts are 48, 91 and 192 for m = 64, 128 and 256. This is far above √m. The grid is too coarse, and m too small, to say how the width grows.

## Result 2: why

`gain_study.py` follows a tiny error along the clean states and measures its growth per step (own seeds, two for each row).

| m | n | one | map | two |
|---|---|---|---|---|
| 64 | 48 | 1.14, 1.14 | 1.01, 1.04 | 0.83, 0.80 |
| 64 | 64 | 1.09, 1.08 | 1.09, 1.08 | 0.74, 0.70 |
| 128 | 68 | 1.21, 1.24 | 1.22, 1.24 | 0.89, 0.89 |
| 128 | 91 | 1.24, 1.22 | 1.06, 1.06 | 0.83, 0.84 |

Below 1 errors die out, above 1 they grow. In every trained two-layer step they die out, in every other one they grow. This fits the theorems in one point: returning exactly to a fixed format directly after the activation is what the second layer does in Theorem H. It does not prove that trained
networks need two layers.

## Result 3: existence and search are different things

`search_study.py` gives the network the format of Theorem K, and trains only the weights. In this format an exact step with a linear map and 24P ReLU units was found for every random permutation that `one_hidden.py` tried (the theorem proves it for 120P units and almost every permutation).

- m = 64, noise 0.3: with 64 units most features are lost after ten steps, with 128 units 79% to 94% of the features survive 100 steps, with 192 units 98% to 100%, with 256 units all. So a linear-map step *can* become self-cleaning by training, but here with at least twice as many units as features.
- m = 1,024, noise 0.3, one seed: with 256, 512 and 768 units (768 = 24P) single steps are read without error, but after ten steps nothing is left. For m = 1,000 exact steps with 768 units were built for 20 random permutations. Longer training, other noise or another optimiser might find it; this was not tried.
- m = 64, without noise in training: single steps are almost exact (error 0.0003), yet no chain lasts 100 steps. Without noise nothing teaches the network to clean.

## Result 4: two active features

m = 64, a state is the sum of two format vectors, so it depends only on the set. After 1 / 10 / 100 steps, mean of two seeds:

| n | one | map | two |
|---|---|---|---|
| 32 | 51 / 0 / 0 | 70 / 0 / 0 | 69 / 0 / 0 |
| 64 | 100 / 100 / 43 | 100 / 100 / 44 | 100 / 94 / 1 |
| 128 | 100 / 100 / 79 | 100 / 100 / 5 | 100 / 100 / 2 |

Here "two" has no advantage: at n = 64 "one" and "map" last longer, at n = 128 "one" does. No kind lasts for 100 steps. So the advantage of two layers in Result 1 is a finding for one active feature.

## Correction

The first study (`trained.py`) reported that no trained network survives ten steps and that training does not find a self-cleaning step. **That was an artefact.** Many ReLU units at the output were off from the start and got no gradient, so they could not learn; the error stayed near 0.5 even with more neurons than features.
The new study lets the ReLUs leak a little (slope 0.1, going down to 0) in the first half of the training. At the end they are ordinary ReLUs. This was changed after the problem had been seen in a first run of the new study; a check with two seeds at m = 64 showed the difference, and then the whole study was run
with fixed settings. The old programs and tables are kept.

## Real language models

I did not test one. Others have asked whether language models clean up small errors, as computation in superposition would need. Ferreira da Silva and Heimersheim (arXiv:2606.24964) disturb the residual stream of six models of up to 9 billion parameters, find that small disturbances are damped, and find that some candidate
feature directions are treated differently from random ones. They call this consistent with error correction, not a proof of it. Janiak and others (arXiv:2409.17113) find stable regions in the residual stream that appear during training (I read only the abstract of this one). As far as I read them, neither says how many layers the correction takes. The toy
results here suggest what to measure: the growth of a tiny error per block.

## Limits

Toy networks, at most 1,024 features, two or three seeds (one for m = 1,024), one optimiser, one training length, random permutations, no attention and no residual connection. Width is the only size that was varied in Result 1.
