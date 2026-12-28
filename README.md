# The logarithmic gap for computation in superposition

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25605982.svg)](https://doi.org/10.5281/zenodo.25605982)

A neural network computes *in superposition* when it handles more features than it has neurons. Adler and Shavit ([arXiv:2409.15318](https://arxiv.org/abs/2409.15318)) asked how few neurons this takes. Two basic tasks are to permute m features and to compute m′ pairwise ANDs of m features. For networks of constant depth with O(1) bits per parameter on average, they proved that most instances need Ω(√(m′ log m′)) neurons and that O(√m′ · log m′) are enough, where m′ = m for permutations. That leaves a factor of √(log m′).

This repository contains a paper, a Lean 4 proof and test programs that show where the factor comes from:

- **The lower bound can be reached if the code may be chosen.** O(√(m′ log m′)) neurons are enough for both tasks, where m ≤ 2m′. This holds for a designed code of dimension O(log² m), and with high probability for a random code with a constant number of blocks of size Θ(√(m′ log m′)) and one active unit per block. The networks have constant depth and O(1) bits per parameter on average, and they are exact on every input with at most two active features. They first decode the input into clean bits.
- **The factor is a property of the code.** Take random output codes with independent entries and Θ(log m) expected ones per feature, as in the construction of Adler and Shavit. If networks with n neurons per layer and O(n²) bits in all write such a code exactly with probability at least ½, then n = Ω(√m · log m) for large m. This holds for every permutation if the input code is independent of the output code. If the codes are equal, it holds for permutations with at most m/2 cycles, hence for almost all.

## Limits

- At most two features are active at a time.
- The constants are large, above all for random codes, where the proved width is 110·w·q with w ≥ 7 blocks of size q ≈ √(m log m). The result is about growth, not about practical networks.
- It shows what is possible. It says nothing about what trained networks do.
- The lower bound for the output code assumes that the code is written exactly.
- The lower bound Ω(√(m′ log m′)) is due to Adler and Shavit and holds for most instances, not for each one.

## Contents

| Path | What it is |
|---|---|
| [`paper/gap.pdf`](paper/gap.pdf) | The paper ([source](paper/gap.tex)) |
| [`paper/layers.pdf`](paper/layers.pdf) | Draft on layers per step, Theorems H--K ([source](paper/layers.tex)); not peer reviewed |
| [`notes/`](notes) | Theorem notes A--N with exact scope and limits |
| [`formal/`](formal/README.md) | The Lean 4 proof, with a table of what it covers |
| [`programs/`](programs) | Programs that build the networks and test them |

## Checking it

**The Lean proof.** Install Lean with [elan](https://github.com/leanprover/elan), then:

```sh
cd formal
lake exe cache get
lake build
lake env lean SuperGap/Axioms.lean
```

The Lean version is 4.38.0-rc2, a release candidate, with the matching Mathlib tag. The last command prints the axioms used by each main result. They are `propext`, `Classical.choice` and `Quot.sound`. The final statements are in [`Final.lean`](formal/SuperGap/Final.lean), [`Size.lean`](formal/SuperGap/Size.lean) (`upper`), [`Lower.lean`](formal/SuperGap/Lower.lean) and [`Cor.lean`](formal/SuperGap/Cor.lean).

**The programs.** They need Python 3 with NumPy and SciPy.

```sh
cd programs
python3 check_paper.py     # seconds: every construction, from the formulas in the paper
python3 test_general.py    # seconds: the designed code for every small m
python3 test_designed.py   # minutes: up to m = 2^18, needs about 1 GB of memory
python3 random_code.py     # minutes: random codes, needs about 1.5 GB of memory
```

The programs test the constructions. The proofs are in the paper, and the main ones are also in the Lean files.

## Status

On branch `research/signed-codes` (and fix branches from it) the main theorem statements A--N are checked in Lean, but not every statement or gloss in the notes is. The layers draft covers H--K; L--N are in `notes/one-format.md`. Constants are large and no expert has reviewed the new theorems. [`formal/README.md`](formal/README.md) lists what is covered and what is not, and [`formal/CHECK.md`](formal/CHECK.md) points to the logs of the check. The paper has not been peer reviewed. We found no earlier treatment of this gap by a change of the code, but we may have missed one. Corrections are welcome as issues.

## Author

Sai Arun Gunuganti ([@saiarung27](https://github.com/saiarung27)). This work was AI-assisted.

## License

Copyright 2026 Sai Arun Gunuganti.

- The paper, meaning everything in `paper/`, is under [CC BY 4.0](paper/LICENSE).
- Everything else is under [Apache 2.0](LICENSE).
