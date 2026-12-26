# Logs of the experiments for Theorem K and of the training study, 26 December 2026 (UTC)

One run of `log_run.py` on a clean clone of commit 73890d1, with the names of the eight programs. The tables in `programs/depth` come from an earlier run of the same programs on another clean clone (`training_m64_m128`, `one_hidden` and `one_hidden_noise`: from runs before that).
Every program ended with exit code 0, and every new table equals the committed one, apart from the times: see [`compare.log`](compare.log).

| Log | What it is |
|---|---|
| [`one_hidden.log`](one_hidden.log) | the network of Theorem K, m up to 1,048,576; hard permutations; AND gates |
| [`one_hidden_noise.log`](one_hidden_noise.log) | the same with errors in the state |
| [`training_m64_m128.log`](training_m64_m128.log), [`training_m256.log`](training_m256.log) | three kinds of trained steps, one active feature |
| [`training_two_active.log`](training_two_active.log) | the same with two active features |
| [`gain.log`](gain.log) | growth of a tiny error per step |
| [`search.log`](search.log), [`search_m1024.log`](search_m1024.log) | training in the format of Theorem K |

Each `.csv` is the table that the program of the same name wrote. The columns of a row in a `.log` file are those of the table.

## How to reproduce

With numpy, scipy and jax (versions in the logs), in `programs/depth`:

```sh
python3 log_run.py logs/new one_hidden one_hidden_noise training_m64_m128 gain training_two_active search search_m1024 training_m256
```

About 45 minutes on two cores; exit code 0 if everything ran and all tables agree. All seeds are fixed. The trained networks may differ in the last digits with another version of jax or another processor; then the comparison fails.

## Read this before you use the numbers

1. **The training set-up was changed after a first result had been seen.** In a first run (m = 64, up to n = 128) the ReLUs did not leak, and the all-ReLU steps kept a large error even with more neurons than features, because output units were off from the start. The leak was added, checked at
   m = 64 with n = 48 and 96, and then everything was run with fixed settings. That first run is not in the repository; the same effect is in `trained_results.csv`.
2. Few seeds: three for m = 64 and 128, two for m = 256, for two active features and for `gain`, one for m = 1,024.
3. `one_hidden`: half of the inputs for AND gates are planted, so that gates fire. "hard" rows with `renamed = 0` have layers without tables; that is the expected failure and not an error of the program.
4. `one_hidden_noise` uses floating point numbers. "Exact" means off by less than 10⁻⁶. After a wrong state the chain goes on from it, so later steps of the same chain count as wrong too.
5. These are experiments, not proofs.
