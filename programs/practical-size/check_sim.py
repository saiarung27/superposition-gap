"""Independent check of sim.c: the same task with explicit weight matrices and ReLU layers in numpy.
The random codes differ, so failure rates are compared, not single trials."""
import subprocess, numpy as np, run
subprocess.run(["gcc", "-O3", "-march=native", "-o", run.SIM, run.HERE + "/sim.c", "-lm"], check=True)
relu = lambda x: np.maximum(x, 0)

def net_rate(m, n, L, s, K, v, T, seed, kind):
    g = np.random.default_rng(seed)
    C = (g.random((m, n)) < L / n).astype(np.int32)
    if kind == "sgn": C *= g.choice([-1, 1], size=C.shape)
    H = np.zeros((m, n), np.int32)
    for k in range(m): H[k, g.choice(n, K, replace=False)] = 1
    lit = np.zeros((m, n), np.int32)
    for k in range(m):
        q = np.flatnonzero(C[k] > 0); lit[k, q if kind == "exact" else g.permutation(q)[:s]] = 1
    N = np.abs(C).sum(1); got = lit.sum(1)
    if kind == "exact": w = 1.
    elif kind == "new": w = max(.5, N.max() / (2 * s))
    else: w = max((N[got > 0] / (2 * np.maximum(got[got > 0] - 1, 1))).max(), .5)
    M = (lit.T @ H > 0).astype(np.int32)                      # n x n, 0/1 weights
    W1 = np.vstack([M, M]); b1 = np.r_[np.full(n, -(K - 1)), np.full(n, -K)]     # 2n ReLUs
    W2 = np.hstack([w * np.eye(n), -w * np.eye(n)])                              # n ReLUs
    bad = 0
    for _ in range(T):
        A = g.choice(m, v, replace=False)
        y = relu(W2 @ relu(W1 @ H[A].sum(0) + b1))
        on = (2 * (C @ y) >= N - 1e-6) & (N > 0)              # threshold readout, all m features
        want = np.zeros(m, bool); want[A] = True
        bad += (on != want).any()
    return bad / T

for kind, d in (("new", (350, 32, 16, 5)), ("exact", (380, 20, 0, 5)), ("sgn", (320, 40, 13, 5))):
    for v in (1, 2):
        n, L, s, K = d; n = n if v == 1 else int(1.75 * n)
        a = [net_rate(1024, n, L, s, K, v, 400, sd, kind) for sd in range(12)]
        b = [run.fail(1024, n, L, s, K, v, 1000, (sd,), kind)[0] for sd in range(200, 260)]
        print(kind, "v=%d n=%d" % (v, n), "matrices %.4f +- %.4f" % (np.mean(a), np.std(a) / 12 ** .5),
              " sim.c %.4f +- %.4f" % (np.mean(b), np.std(b) / 60 ** .5))
