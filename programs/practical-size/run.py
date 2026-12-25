"""How long must the code be at practical sizes?  (experiment, not a proof)

Task: m features, at most v active. A two-layer network turns the input code of the active set into an
output, and the threshold readout is applied to ALL m features. A trial succeeds only if every one of
the m answers is right. For each design we look for the smallest code length n with at most 1% failures.

Designs
  new    0/1 output code; the network lights s positions of each target, all with one weight (Theorem C)
  exact  0/1 output code; the network writes the whole code word with weight 1 (Adler-Shavit style)
  sgn    +1/-1/0 output code; the network lights s of the +1 positions of each target
Input code: K random ones per feature. Memory unit: a 0/1 step made of two ReLUs, so the widest layer
has 2n neurons.

1. A formula proposes settings (L, s, K). 2. Simulation (code seeds 1, 2) shrinks n
and fine-tunes the settings. 3. n is checked on
new codes (seeds 101, ...) and raised by 2% until at most 1% of trials fail there.
usage: python run.py out.csv [m ...]
"""
import math, subprocess, sys, time, os
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from scipy.stats import binom, poisson

HERE = os.path.dirname(os.path.abspath(__file__)); SIM = "/tmp/practical_size_sim"
GRID = {"new": [16, 20, 26, 32, 40, 50, 65, 80, 100, 130], "exact": [10, 12, 14, 16, 18, 20, 23, 26, 32],
        "sgn": [22, 26, 32, 40, 52, 65, 80, 100, 130, 170]}

def predict(m, n, L, s, K, v, kind):
    p = L / n
    if p > .5 or K >= n: return 1e9
    ss = L if kind == "exact" else s
    u = binom.isf(1 / m, n, p) + 1
    w = 1. if kind == "exact" else max(.5, u / (2 * s))
    if kind == "sgn":                    # weakest column: c entries +1, about L/2 entries -1
        c = max(int(binom.isf(1 - 1 / m, n, p / 2)), 1)
        w = max((c + L / 2) / (2 * max(min(c, s) - 1, 1)), u / (2 * max(s - 1, 1)))
    ld = m * ss / n; l = np.arange(0, int(ld + 12 * np.sqrt(ld) + 20))
    spur = n * float((poisson.pmf(l, ld) * binom.sf(K - 1, v * K, 1 - (1 - K / n) ** l)).sum())
    if spur > 5 * v * ss: return 1e9
    T = int(round(v * ss + spur)); q = max(n - T, 1)
    empty = float(binom.pmf(0, T, p) * binom.pmf(0, q, p))
    if kind == "sgn":
        o = np.arange(0, min(T, 400) + 1)[:, None]; a = np.arange(0, min(T, 400) + 1)[None, :]
        P = binom.pmf(o, T, p) * np.where(a <= o, binom.pmf(a, o, .5), 0)
        lim = np.floor(2 * w * (2 * a - o) - o + 1e-9)
        miss = float(binom.pmf(0, n, p / 2))
    else:
        o = np.arange(0, min(T, 600) + 1); P = binom.pmf(o, T, p); lim = np.floor((2 * w - 1) * o + 1e-9)
        miss = float(binom.pmf(0, n, p))
        if kind == "new":
            c = np.arange(0, s); miss = float(binom.pmf(c, n, p)[2 * w * c < c].sum()) + miss
    f = float((P * np.where(lim >= 0, binom.cdf(lim, q, p), 0)).sum()) - empty
    return m * max(f, 0) + v * miss

def candidates(m, v, kind, target=.004, top=6):
    """best (n, L, s, K) by the formula for each density L, the `top` best of them"""
    res = []; lo0 = int(m ** .5); cap = min(65000, 60 * lo0)
    for L in GRID[kind]:
        out = []
        for s in ([0] if kind == "exact" else [3, 4, 5, 6, 8, 10, 13, 16, 20, 26, 32]):
            if kind != "exact" and s > {"new": .6, "sgn": .35}[kind] * L: continue
            for K in [3, 4, 5, 6, 7, 8, 10, 12, 14]:
                hi = int(min(cap, min([o[0] for o in out], default=cap) * 1.12)); lo = lo0
                if predict(m, hi, L, s, K, v, kind) > target: continue
                while hi - lo > max(2, hi // 100):
                    mid = (lo + hi) // 2
                    if predict(m, mid, L, s, K, v, kind) <= target: hi = mid
                    else: lo = mid
                out.append((hi, L, s, K))
        if out: res.append(min(out))
    return sorted(res)[:top]

def fail(m, n, L, s, K, v, T, seeds, kind):
    b = t = 0; worst = 0
    for sd in seeds:
        x = subprocess.run([SIM, *map(str, [m, n, L, s, K, T, sd, 3 if kind == "exact" else 2, int(kind == "sgn"), v])],
                           capture_output=True, text=True, check=True).stdout.split()
        i = 6 * (v - 1); assert int(x[i]) == v and int(x[i + 1]) > 0
        b += int(x[i + 2]); t += int(x[i + 1]); worst = max(worst, int(x[i + 2]) / int(x[i + 1]))
    return b / t, b, t, worst

def measure(m, v, kind):
    T = 2000 if m <= 65536 else 800 if m <= 262144 else 300
    search = (1, 2) if m <= 65536 else (1,); best = None
    ok = lambda n, L, s, K: fail(m, n, L, s, K, v, T, search, kind)[0] <= .01
    def shrink(lo, hi, *d):              # hi works; smallest working n above lo, to 1.5%
        while hi - lo > max(3, hi // 66):
            mid = (lo + hi) // 2
            if ok(mid, *d): hi = mid
            else: lo = mid
        return hi
    for n0, *d in candidates(m, v, kind, top=8 if m <= 65536 else 4):
        hi = best[0] * 98 // 100 if best else int(1.3 * n0)
        while not ok(hi, *d):
            if best or hi > 4 * n0: hi = 0; break
            hi = hi * 13 // 10
        if hi: best = (shrink(int(.7 * min(n0, hi)), hi, *d), *d)
    moved = m <= 262144                  # fine tuning: change one setting at a time while it helps
    while moved:
        moved = False; n, L, s, K = best
        for d in [(L, s, K - 1), (L, s, K + 1), (int(L * 1.12), s, K), (int(L / 1.12), s, K)] + (
                 [] if kind == "exact" else [(L, int(s * 1.25) + 1, K), (L, max(2, int(s / 1.25)), K)]):
            if d[2] > 1 and ok(best[0] * 98 // 100, *d):
                best = (shrink(int(.8 * best[0]), best[0] * 98 // 100, *d), *d); moved = True; break
    n, L, s, K = best; seeds = range(101, 106 if m <= 262144 else 104)
    while True:
        r, b, t, worst = fail(m, n, L, s, K, v, T, seeds, kind)
        if r <= .01: return n, L, s, K, b, t, len(seeds), round(worst, 4)
        n = int(n * 1.02) + 1

if __name__ == "__main__":
    subprocess.run(["gcc", "-O3", "-march=native", "-o", SIM, HERE + "/sim.c", "-lm"], check=True)
    ms = [int(a) for a in sys.argv[2:]] or [2 ** k for k in (10, 12, 14, 16, 18, 20)]
    out = open(sys.argv[1], "a", buffering=1)
    if out.tell() == 0: out.write("m,v,design,n,L,s,K,fails,trials,codes,worst_code,seconds\n")
    def go(j):
        t = time.time(); r = measure(*j); out.write(",".join(map(str, (*j, *r, round(time.time() - t)))) + "\n")
    with ThreadPoolExecutor(2) as ex: list(ex.map(go, [(m, v, k) for m in ms for v in (1, 2, 3) for k in GRID]))
