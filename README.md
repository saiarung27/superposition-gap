# The logarithmic gap for computation in superposition

A neural network computes *in superposition* when it handles more features than it has neurons. Adler and Shavit ([arXiv:2409.15318](https://arxiv.org/abs/2409.15318)) asked how few neurons this takes. For two basic tasks on m features, permuting them and computing m pairwise ANDs, they proved that about √(m log m) neurons are needed and that √m · log m are enough. That leaves a factor of √(log m).

This repository contains a paper, a Lean 4 proof and test programs that show where the factor comes from:

- **The lower bound can be reached.** With a suitable code for the features, or with a random code that has a constant number of ones per feature, O(√(m log m)) neurons are enough for both tasks. The networks have constant depth and O(1) bits per parameter on average, and they are exact on every input with at most two active features.
- **The factor is a property of the code.** For random output codes with independent entries and about log m ones per feature, as in the construction of Adler and Shavit, any network that writes the code exactly needs Ω(√m · log m) neurons. This holds for every permutation if the input code is independent of the output code, and for almost every permutation if the codes are equal.

## Limits

- At most two features are active at a time.
- The constants are large, above all for random codes, where the proved width is 110·w·q with w ≥ 7 blocks of size q ≈ √(m log m). The result is about growth, not about practical networks.
- It shows what is possible. It says nothing about what trained networks do.
- The lower bound for the output code assumes that the code is written exactly.

## Contents

| Path | What it is |
|---|---|
| [`paper/gap.pdf`](paper/gap.pdf) | The paper ([source](paper/gap.tex)) |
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

The last command prints the axioms used by each main result. They are `propext`, `Classical.choice` and `Quot.sound`. The final statements are in [`Final.lean`](formal/SuperGap/Final.lean), [`Size.lean`](formal/SuperGap/Size.lean) (`upper`), [`Lower.lean`](formal/SuperGap/Lower.lean) and [`Cor.lean`](formal/SuperGap/Cor.lean).

**The programs.** They need Python 3 with NumPy and SciPy.

```sh
cd programs
python3 check_paper.py     # seconds: every construction, from the formulas in the paper
python3 test_general.py    # seconds: the designed code for every small m
python3 test_designed.py   # minutes: up to m = 2^18, needs about 1 GB of memory
python3 random_code.py     # minutes: random codes, needs about 1.5 GB of memory
```

The programs test the constructions. The proof is in the paper and in the Lean files.

## Status

The theorems are machine-checked, except for the details listed in [`formal/README.md`](formal/README.md). The paper has not been peer reviewed. We found no earlier treatment of this gap by a change of the code, but we may have missed one. Corrections are welcome as issues.

## Author

Sai Arun Gunuganti ([@saiarung27](https://github.com/saiarung27)). This work was AI-assisted.

## License

Copyright 2026 Sai Arun Gunuganti.

- The paper, meaning everything in `paper/`, is under [CC BY 4.0](paper/LICENSE).
- Everything else is under [Apache 2.0](LICENSE).
