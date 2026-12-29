#!/usr/bin/env python3
"""Exact brute-force check of the dense exact counting bound, m=3, n=2.

Model (mirrors formal/SuperGap/Dense.lean, dense_exact_count):
codewords are dense length-n words, here the 2^n = 4 words {0,1}^2
(0/1 format). A codebook is c : Fin m -> codeword; there are
(2^n)^m = 64. A function f : codeword -> codeword stands in for one
fixed network. pi is the 3-cycle k -> k+1 mod 3 (cycles pi = 1).
A codebook is good for f iff f(c_k) = c_{pi k} for all k.

Prediction (dense_exact_count with B = 0, one function):
per-f good count <= 2^(cycles pi * n) = 2^(1*2) = 4, of 64.
Union form (B bits, at most 2^B functions): good for some f in a set
F of size 2^B is at most 2^(B + cycles pi * n).

Controls (the harness must be able to fail):
* mutation r=0: the bound 2^(0*n) = 1 is violated (max good = 4 > 1),
  so the cycle term is load-bearing and this test can detect its loss.
* pi = identity: cycles = m = 3, bound 2^(3*2) = 64 = all codebooks;
  f = identity indeed has all 64 good (vacuous case, as stated).
* designed/compressible codebook: c = (0, 1, 2) is exactly realised
  by some f (the 3-cycle on codewords), i.e. exceptional codebooks
  exist; the theorem counts them, it does not forbid them.

Exhaustive and deterministic: all 256 functions, all 64 codebooks.
Writes dense_exact_brute_v1.csv next to this script; exits nonzero
on any failed assertion.
"""
import csv
import itertools
import os
import sys
from collections import Counter

M, N = 3, 2
WORDS = list(range(2 ** N))                 # 4 dense codewords
CODEBOOKS = list(itertools.product(WORDS, repeat=M))   # 64
FUNCTIONS = list(itertools.product(WORDS, repeat=len(WORDS)))  # 256
PI_CYCLE = [(k + 1) % M for k in range(M)]  # one 3-cycle, cycles = 1
PI_ID = list(range(M))                      # cycles = 3


def good_count(f, pi):
    return sum(1 for c in CODEBOOKS
               if all(f[c[k]] == c[pi[k]] for k in range(M)))


def main():
    rows = []

    def record(check, value, bound, ok):
        rows.append({"check": check, "value": value, "bound": bound,
                     "pass": int(ok)})
        assert ok, f"FAILED: {check}: value={value} bound={bound}"

    assert len(CODEBOOKS) == 64 and len(FUNCTIONS) == 256

    # Main exhaustive check: per-function bound 2^(cycles*n) = 4.
    counts = [good_count(f, PI_CYCLE) for f in FUNCTIONS]
    bound = 2 ** (1 * N)
    record("max_good_per_function_pi_3cycle", max(counts), bound,
           max(counts) <= bound)
    record("functions_checked", len(FUNCTIONS), 256, len(FUNCTIONS) == 256)
    record("codebooks_total", len(CODEBOOKS), 64, len(CODEBOOKS) == 64)
    # Tightness: some f attains the bound (3-cycle on codewords + fixpoint).
    record("bound_attained", max(counts), bound, max(counts) == bound)
    dist = Counter(counts)
    for gc in sorted(dist):
        rows.append({"check": f"dist_good_count_{gc}_num_functions",
                     "value": dist[gc], "bound": "", "pass": 1})
    assert sum(dist.values()) == 256
    assert sum(gc * k for gc, k in dist.items()) == sum(counts)

    # Union form: B = 2 bits -> a set F of 4 functions; bound 2^(2+2) = 16.
    # Deterministic F: identity, complement, bit-swap, rotate-by-one.
    f_id = tuple(WORDS)
    f_comp = tuple(w ^ 0b11 for w in WORDS)
    f_swap = tuple(((w & 1) << 1) | (w >> 1) for w in WORDS)
    f_rot = tuple((w + 1) % 4 for w in WORDS)
    big_f = [f_id, f_comp, f_swap, f_rot]
    union_good = sum(1 for c in CODEBOOKS if any(
        all(f[c[k]] == c[PI_CYCLE[k]] for k in range(M)) for f in big_f))
    record("union_good_B2", union_good, 2 ** (2 + 1 * N),
           union_good <= 2 ** (2 + 1 * N))

    # Control 1 (mutation): dropping the cycle term (r = 0) must FAIL.
    record("mutation_r0_bound_violated", max(counts), 2 ** (0 * N),
           max(counts) > 2 ** (0 * N))

    # Control 2: pi = identity is vacuous; f = id realises all 64.
    record("pi_identity_f_identity_good", good_count(f_id, PI_ID), 64,
           good_count(f_id, PI_ID) == 64)
    id_counts = [good_count(f, PI_ID) for f in FUNCTIONS]
    record("pi_identity_max_good", max(id_counts), 2 ** (3 * N),
           max(id_counts) <= 2 ** (3 * N))

    # Control 3: a designed codebook is exactly realisable (exceptional,
    # counted, not forbidden): c = (0,1,2) under the 3-cycle
    # f = (0->1, 1->2, 2->0, 3->3), which also attains the bound.
    f_3cycle = (1, 2, 0, 3)
    c_designed = (0, 1, 2)
    ok = all(f_3cycle[c_designed[k]] == c_designed[PI_CYCLE[k]]
             for k in range(M)) and good_count(f_3cycle, PI_CYCLE) == bound
    record("designed_codebook_realised", int(ok), 1, ok)

    out = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "dense_exact_brute_v1.csv")
    with open(out, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=["check", "value", "bound", "pass"])
        w.writeheader()
        w.writerows(rows)
    for r in rows:
        print(r)
    print(f"OK: wrote {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
