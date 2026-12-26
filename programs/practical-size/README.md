# How long must the code be at practical sizes?

An experiment, not a proof. The constants in the proofs of Theorems C to F are astronomically large. Here the
settings are tuned for each size instead.

**Task.** m features, a random set of v of them active, a network of depth 2, and Adler and Shavit's threshold
readout applied to all m features. (The permutation is the identity, which makes no difference because the
codes are random.) A trial counts as correct only if all m answers are right. The table gives the smallest
code length n found with at most 1% wrong trials.

**Designs.**
- `exact`: 0/1 code, the network writes the whole pattern of each target, as Adler and Shavit's network does.
- `new`: 0/1 code, the network lights only s positions of each target, with one common weight (Theorem C).
- `±1` (`sgn`): the same with a +1/−1/0 code, lighting s of the +1 positions. It uses one common weight, set for
  the weakest column. This is the simple network of Theorem C, not the one of Theorem F.

The input code has K random ones per feature, the same K for all. Each hidden unit is a step made of two ReLUs,
so **the widest layer has 2n neurons**. The last column is the number of features per neuron in that layer.
Below 1 there is no saving over one neuron per feature.

Exactly 1 active:

| m | exact | new | ±1 | new vs exact | ±1 vs new | m / (2n), new |
| --- | --- | --- | --- | --- | --- | --- |
| 1,024 | 419 | 387 | 356 | −8% | −8% | 1.3 |
| 4,096 | 800 | 769 | 703 | −4% | −9% | 2.7 |
| 16,384 | 1,654 | 1,503 | 1,568 | −9% | +4% | 5.5 |
| 65,536 | 3,359 | 3,051 | 2,893 | −9% | −5% | 10.7 |
| 262,144 | 6,844 | 6,159 | 5,871 | −10% | −5% | 21.3 |
| 1,048,576 | 14,547 | 12,234 | 11,751 | −16% | −4% | 42.9 |

Exactly 2 active:

| m | exact | new | ±1 | new vs exact | ±1 vs new | m / (2n), new |
| --- | --- | --- | --- | --- | --- | --- |
| 1,024 | 831 | 736 | 681 | −11% | −7% | 0.7 |
| 4,096 | 1,538 | 1,467 | 1,302 | −5% | −11% | 1.4 |
| 16,384 | 3,110 | 2,884 | 2,652 | −7% | −8% | 2.8 |
| 65,536 | 6,144 | 5,715 | 5,258 | −7% | −8% | 5.7 |
| 262,144 | 12,360 | 11,241 | 10,613 | −9% | −6% | 11.7 |
| 1,048,576 | 25,917 | 22,849 | 21,735 | −12% | −5% | 22.9 |

Exactly 3 active:

| m | exact | new | ±1 | new vs exact | ±1 vs new | m / (2n), new |
| --- | --- | --- | --- | --- | --- | --- |
| 1,024 | 1,136 | 1,047 | 1,042 | −8% | −0% | 0.5 |
| 4,096 | 2,087 | 1,971 | 1,789 | −6% | −9% | 1.0 |
| 16,384 | 3,969 | 3,785 | 3,497 | −5% | −8% | 2.2 |
| 65,536 | 8,050 | 7,590 | 6,860 | −6% | −10% | 4.3 |
| 262,144 | 16,345 | 14,738 | 14,007 | −10% | −5% | 8.9 |
| 1,048,576 | 33,074 | 29,530 | 27,727 | −11% | −6% | 17.8 |

**What it shows.**
- For pairs, the network needs fewer neurons than features from somewhere between m = 1,024 and 4,096 on.
- Lighting a few positions instead of writing the whole pattern saves 4 to 16%. The saving tends to grow with
  m, slowly. At these sizes the main saving comes from superposition itself, not from Theorem C.
- ±1 codes need less than 0/1 codes in all cases but one, usually by 4 to 11%.

**What it does not show.**
- 1% of the random active sets may fail. The theorems are about all active sets at once.
- Settings were searched for, not proved best. A difference of 2 to 3% means nothing: the search stops at
  about 1.5%, and at the end n is raised in steps of 2%. At m = 1,048,576 each entry rests on 900 trials
  over 3 codes, so those rows are the least certain.
- All networks here are built by hand. Nothing is trained.
- One step only. The stacked blocks of Theorem E are not tested.

**How the numbers were made.** `python3 run.py results.csv` (about half an hour on two cores; needs gcc, numpy,
scipy). A formula proposes settings, simulation on code seeds 1 and 2 (only 1 for the two largest m) tunes them,
and new code seeds from 101 on give the final check. `results.csv` has the settings, the failures in the final check,
and the failure rate of the worst single code.

**Checks of the simulator.** `check_sim.py` builds the same networks as explicit weight matrices in numpy.
On identical codes and active sets the two programs agreed on the full list of features read in all 14,400
trials (`check_same_codes.py`).

**Logs.** The raw output of a full rerun is in [`logs/2026-12-25-18eaa15`](logs/2026-12-25-18eaa15), with limits you should know: the
seeds of the final check were reused while n was raised, one code can fail more often than 1% (up to 2.55%), and `exact` does
not mean exact output.
