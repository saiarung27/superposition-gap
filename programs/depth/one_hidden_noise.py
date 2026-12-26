"""Small errors in the state are removed by one step of the network of Theorem K, if four ReLUs are used in place of three:
flat(y) = 2 relu(y+3/4) - 2 relu(y+1/4) - 2 relu(y-1/4) + 2 relu(y-3/4) is 1 for |y| <= 1/4 and 0 near every other integer.
Before every step a random error of size exactly e (random signs) is added to every number of the state. eps = 1/(24 Q P P^(2(r+1))) is the
size that the theorem allows (clean_step); larger errors are tried too. Floating point numbers, so "exact" means: off by less than 1e-6.
usage: python3 one_hidden_noise.py out.csv
"""
import os, sys, math, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from one_hidden import Net, ands
if __name__ == "__main__":
    f = open(sys.argv[1], "w"); f.write("kind,m,active,P,eps,error_over_eps,error,steps,states,share_exact,largest_deviation\n")
    for kind, m, v, steps, nin in (("perm", 1000, 1, 10, 1000), ("perm", 4096, 1, 10, 1000), ("perm", 1000, 2, 10, 400), ("and", 400, 2, 5, 200)):
        rng = np.random.default_rng([m, v]); P = math.isqrt(m - 1) + 1; r1 = 2 if kind == "and" else 1; j = np.arange(m)
        lays = [ands(m, rng) if kind == "and" else (rng.permutation(m), j[:, None]) for _ in range(steps)]
        net = Net(m, v, r1, P, (j // P, j % P), 2); W = [net.layer(*l) for l in lays]; assert all(w is not None for w in W)
        nb = 2 * net.kappa; k = len(W[0][0]); R = net.R()[:, :k].tocsr()                     # sums over the tables of an output number
        eps = 1 / (24 * net.Q * P * float(P) ** (2 * r1))
        for fac in (1, 10, 100, 1000):
            G = np.full((net.Q, nin), -1); r = np.random.default_rng(fac)
            for i in range(nin):
                l = r.choice(m, v, replace=False)
                for x, q in zip(l, r.permutation(net.Q)): G[q, i] = x
            X, good, dev = net.state(G).astype(float), 0, 0.
            for t, (B, c) in enumerate(W):
                y = B.astype(float) @ (X + eps * fac * r.choice([-1, 1], X.shape)) + c[:, None]
                X = R @ sum(a * np.maximum(y + o, 0) for a, o in ((2, .75), (-2, .25), (-2, -.25), (2, -.75)))
                G = net.move(G, lays[t]); d = np.abs(X - net.state(G)).max(0); good += int((d < 1e-6).sum()); dev = max(dev, float(d.max()))
            row = [kind, m, v, P, f"{eps:.3g}", fac, f"{eps * fac:.3g}", steps, steps * nin, good / steps / nin, f"{dev:.2g}"]
            f.write(",".join(map(str, row)) + "\n"); f.flush(); print(row, flush=True)
