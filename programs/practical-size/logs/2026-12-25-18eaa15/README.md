# Logs of the practical-size experiment, 25 December 2026, commit 18eaa15

| File | What it is |
|---|---|
| [`raw.log`](raw.log) | every call of the simulator, 2,875 in all, with its settings, its seed and its raw output |
| [`results.csv`](results.csv) | the table written by this run |
| [`compare.log`](compare.log) | this table against the committed `results.csv`: 54 of 54 rows are the same, apart from the time. All rows are recomputed from `raw.log` |
| [`check-same-codes.log`](check-same-codes.log) | the second simulator on the same codes: 14,400 trials, 0 disagreements |
| [`check-sim.log`](check-sim.log) | the second simulator on codes of its own |
| [`check-sim-sgn.log`](check-sim-sgn.log) | a follow-up to one row of `check-sim.log`, see below |

## How to reproduce

With gcc, numpy and scipy (versions in `raw.log`), in `programs/practical-size`:

```sh
python3 log_run.py logs/new                 # runs "python3 run.py results.csv" unchanged; 25 minutes on two cores
python3 log_run.py --compare logs/new       # exit code 0 if all rows agree
python3 check_same_codes.py
python3 check_sim.py
python3 check_sim_sgn.py
```

The seeds are fixed. Seeds 1 and 2 are for the tuning (only 1 for the two largest m), seeds from 101 on for the final check. m goes up to
1,048,576. `log_run.py` and `check_sim_sgn.py` were written for these logs; `run.py` and `sim.c` are those of 18eaa15.

## Read this before you use the numbers

1. **The seeds of the final check were reused.** If the final check failed, n was raised by 2% and checked again on the
   same seeds, until it passed. This happened in 36 of the 54 rows, with up to 6 values of n. So the final check is not a test
   on untouched codes, and the failure rates in it can be a little too low.
2. **1% is the rate over all codes of a row together, not for each code.** One code can be worse. The worst has a failure rate of
   2.55% (m = 4096, one active feature, design `new`). In 33 of the 54 rows the worst code is above 1%.
3. **"exact" is a name for a design, not for an exact output.** In this design the network writes the whole pattern of each target, but its
   output is read with the threshold readout, like the others. The output may contain spurious positions, and a trial
   counts as a success if all m answers are right. It is not a test of exact writing.
4. It is an experiment, not a proof. The proofs do not cover these sizes.

## The two simulators

On the same codes and active sets the two programs agree in every trial. In `check-sim.log` each program draws its own
codes, so only the rates can be compared. There one row is off: `sgn v=2` has 0.133 ± 0.012 against
0.228 ± 0.027. We repeated it with new seeds and more codes, 200 and 1,000. The rates are 0.187 ± 0.010 and
0.197 ± 0.006, a difference of 0.9 standard errors. The failure rate varies a lot from code to code, and 12 codes, as in
`check_sim.py`, are too few for this row.
