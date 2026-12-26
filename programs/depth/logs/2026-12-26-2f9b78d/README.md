# Logs of the experiments in `programs/depth`, 26 December 2026 (UTC), commit 2f9b78d

One run of `log_run.py` on a fresh clone. Every program ended with exit code 0, and every new table equals the committed one, apart from the times.

| File | What it is |
|---|---|
| [`two_layer.log`](two_layer.log), `two_layer.csv` | the network of Theorem H, m up to 1,048,576 |
| [`one_layer.log`](one_layer.log), `one_layer.csv` | smallest width for one layer per step, m up to 1,048,576 |
| [`one_layer_calls.csv`](one_layer_calls.csv) | every call of the simulator for this search, 880 in all, with its seed and its failures |
| [`and_layer.log`](and_layer.log), `and_layer.csv` | the network of Theorem J, m up to 65,536 |
| [`trained.log`](trained.log), `trained.csv` | the trained toy networks, main set-up |
| [`trained_weak_pull.log`](trained_weak_pull.log), `trained_weak_pull.csv` | the same, first set-up |
| [`compare.log`](compare.log) | the new tables against the committed ones: 80 rows, 784 entries, 0 different |

The columns of a row in a `.log` file are those of the table with the same name.

## How to reproduce

With gcc, numpy, scipy and jax (versions in the logs), in `programs/depth`:

```sh
python3 log_run.py logs/new      # 26 minutes on two cores; exit code 0 if everything ran and all tables agree
```

All seeds are fixed. They are set in the programs. The trained networks may differ in the last digits with another version of jax or another processor; then the comparison fails.

## Read this before you use the numbers

1. **`one_layer`: the seeds of the final check were reused.** The search uses code seed 1. The final check uses seeds 101 to 103; if it failed, n was raised by 2% and checked again on the
   same seeds. This happened in 8 of the 12 rows. The failure rates of the final check can be a little too low.
2. **`one_layer`: 1% is the rate over the three codes together.** The worst single code has 1.5% (m = 65,536, two active features).
3. **`and_layer`: part of the inputs is planted**, so that AND gates fire at all: 269 of them did in 10,800 checks. With inputs chosen purely at random almost no gate would fire. The checks compare all state
   neurons, not only the reading.
4. **`trained`: the main set-up was chosen after the first one had been seen.** The first set-up (`weak`) left all networks at chance after ten steps. The scoring was then tested, and the pull to the format, the noise and the training time
   were raised. Both results are kept. One size (m = 256), two seeds, one optimiser: a hint, not a result about trained networks.
5. An early version of `and_layer.py` had an int8 overflow, which was found and fixed before the first commit. A first, larger run of `trained.py` was stopped because it was too slow. Its output was not kept.
6. These are experiments, not proofs.
