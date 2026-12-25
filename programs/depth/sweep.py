"""Smallest code length n for ONE layer per stacked step (experiment, not a proof).

For each m and v (exactly v active features), and each number s of lit positions per feature:
smallest n such that at most 1% of trials fail over 10 stacked steps (fresh random permutation each
step, state and readout checked at every step). Search on code seed 1 (bisection to 1.5%), then the
best s is checked on fresh codes (seeds 101-103) and n is raised by 2% until at most 1% of their
trials fail. This mirrors programs/practical-size/run.py of the superposition-gap repository.
Each unit is a step made of two ReLUs, so the widest layer has 2n neurons.
build: gcc -O3 -march=native -o onelayer onelayer.c
usage: python sweep.py out.csv evals.csv
"""
import math, subprocess, sys, os, time
from concurrent.futures import ThreadPoolExecutor
EXE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "onelayer")
K, T = 10, 1000
MS = [2 ** k for k in (10, 12, 14, 16, 18, 20)]
LOG = None

def run(m, n, s, v, seed, maxfail):
    out = subprocess.run([EXE, *map(str, [m, n, s, v, K, T, seed, maxfail])], capture_output=True, text=True, check=True).stdout.split()
    done, fails, rf, sf = map(int, out)
    LOG.write(f"{m},{v},{s},{n},{seed},{done},{fails},{rf},{sf}\n")
    return done, fails

def ok(m, n, s, v, seed=1):
    lim = T // 100                      # at most 1% of T failures
    done, fails = run(m, n, s, v, seed, lim + 1)
    return fails <= lim

def poisson_sf(k, mu):                  # P(Pois(mu) >= k)
    term = math.exp(-mu); c = term
    for i in range(1, k): term *= mu / i; c += term
    return max(0.0, 1 - c)

def guess(m, s, v):                     # rough start: K * n * P(Pois(v m s^3 / n^2) >= s) = 0.005
    lo, hi = s + 1, 400 * int(math.sqrt(m)) + 100
    f = lambda n: K * n * poisson_sf(s, v * m * s ** 3 / n ** 2) - 0.005
    if f(hi) > 0: return hi
    while hi - lo > 2:
        mid = (lo + hi) // 2
        if f(mid) > 0: lo = mid
        else: hi = mid
    return hi

def min_n(m, s, v):
    hi = max(s + 2, guess(m, s, v))
    tries = 0
    while not ok(m, hi, s, v):
        hi = int(hi * 1.3) + 1; tries += 1
        if tries > 12: return None
    lo = max(s + 1, int(hi / 1.3))
    while lo < hi and ok(m, lo, s, v): hi = lo; lo = max(s + 1, int(lo / 1.3))
    while hi - lo > max(3, hi // 66):
        mid = (lo + hi) // 2
        if ok(m, mid, s, v): hi = mid
        else: lo = mid
    return hi

def measure(m, v):
    t0 = time.time(); best = None; per_s = {}; worse = 0; s = 2
    while s <= 40 and worse < 3:
        n = min_n(m, s, v); per_s[s] = n
        if n is not None and (best is None or n < best[0]): best = (n, s); worse = 0
        elif n is None or n > 1.0 * best[0]: worse += 1
        s += 1
    n, s = best
    while True:                          # check on fresh codes
        tot = fl = 0
        for sd in (101, 102, 103):
            d, f = run(m, n, s, v, sd, 10 ** 9); tot += d; fl += f
        if fl <= tot // 100: break
        n = int(n * 1.02) + 1
    return n, s, fl, tot, per_s, round(time.time() - t0)

if __name__ == "__main__":
    out = open(sys.argv[1], "w", buffering=1); LOG = open(sys.argv[2], "w", buffering=1)
    LOG.write("m,v,s,n,seed,trials_done,fails,readout_fails,state_fails\n")
    out.write("m,v,n,s,fails,trials,mean_false_mass,n_over_sqrt_m,n_over_sqrt_mlnm,n_over_sqrtm_lnm,seconds,n_by_s\n")
    def go(job):
        m, v = job; n, s, fl, tot, per_s, sec = measure(m, v)
        mu = v * m * s ** 3 / n ** 2
        bys = ";".join(f"{k}:{per_s[k]}" for k in sorted(per_s))
        out.write(f"{m},{v},{n},{s},{fl},{tot},{mu:.3f},{n/math.sqrt(m):.2f},{n/math.sqrt(m*math.log(m)):.3f},{n/(math.sqrt(m)*math.log(m)):.3f},{sec},{bys}\n")
        print("done", m, v, n, s, sec, flush=True)
    jobs = [(m, v) for m in MS for v in (1, 2)]
    with ThreadPoolExecutor(2) as ex: list(ex.map(go, jobs))
