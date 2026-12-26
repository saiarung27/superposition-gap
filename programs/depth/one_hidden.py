"""One ReLU layer per step, with one fixed linear map R after the last layer (Theorem K). Exact integers.

This builds the network of the proof: units (output slot s, pattern o of taken slots, output key p, table c, side b), three ReLUs each,
  y = code of the inputs - table(key b of input 0) - big * (taken slots differ from o),   relu(y+1) - 2 relu(y) + relu(y-1) = [y = 0].
The tables come from a maximum matching (Hall's theorem) with kappa tables; the proof uses kappa = 5F or 43, here kappa = 2 is tried first.
kinds of layers:
  perm    random permutations, keys in the given order                                                    (one_hidden_perm)
  hard    permutations that send squares of keys into single keys: no tables exist in the given order,
          but they do after the features are renamed at random before the keys are read                   (any_list)
  and     random layers of 2-input AND gates and copies, F = 1, two active features                        (one_hidden)
"merged" means that the network was run as a plain ReLU network: weights B_(t+1) R multiplied out, T layers, then R once.
usage: python3 one_hidden.py out.csv
"""
import sys, time, math, itertools
import numpy as np, scipy.sparse as sp
from scipy.sparse.csgraph import maximum_bipartite_matching

def tables(keys, S0, out, P, kappa):
    """share the outputs out among tables: T[p, b, c, key] = output or -1; None if impossible"""
    n = len(out); c = np.arange(kappa); T = np.full((2 * P, 2, kappa, P), -1)
    for q in (0, 1):                                                     # which key of the output
        cls = keys[q][out]
        cols = np.concatenate([((cls * 2 * P + b * P + keys[b][S0])[:, None] * kappa + c) for b in (0, 1)], 1)
        G = sp.csr_matrix((np.ones(cols.size, np.int8), cols.ravel(), np.arange(0, cols.size + 1, 2 * kappa)), (n, 2 * P * P * kappa)); G.sort_indices()
        r = maximum_bipartite_matching(G, perm_type="column")
        if (r < 0).any(): return None
        u = r // kappa % (2 * P); T[q * P + cls, u // P, r % kappa, u % P] = out
    return T

class Net:
    def __init__(s, m, v, r1, P, keys, kappa):
        s.m, s.v, s.r1, s.P, s.keys, s.kappa, s.Q = m, v, r1, P, keys, kappa, v ** r1
        s.sl = list(itertools.product(range(v), repeat=r1)); s.pat = [o for l in range(v + 1) for o in itertools.combinations(range(s.Q), l)]
        s.rk = {o: list(o) + [x for x in range(s.Q) if x not in o][:v - len(o)] for o in s.pat}
        s.code = keys[0] * P + keys[1]; s.N = P * P; s.big = s.N ** r1
        s.units = [(x, o) for x in range(s.Q) for o in s.pat if all(s.rk[o][t] in o for t in s.sl[x])]        # the others are always off
    def layer(s, out, S):
        """input weights B and biases c of the units before the shifts +1, 0, -1; S = inputs of each output, one column per input"""
        P, Q = s.P, s.Q; T = tables(s.keys, S[:, 0], out, P, s.kappa)
        if T is None: return None
        lists = np.full(s.m, s.big); lists[out] = sum(s.N ** i * s.code[S[:, i]] for i in range(s.r1))
        F = np.where(T >= 0, lists[T], s.big)                            # thresholds, big where the table has no entry
        nb = 2 * P * 2 * s.kappa; B = np.zeros((len(s.units) * nb, Q * 2 * P), np.int64); c = np.zeros(len(B), np.int64); a = np.arange(P)
        for z, (x, o) in enumerate(s.units):
            W = B[z * nb:(z + 1) * nb].reshape(2 * P, 2, s.kappa, Q, 2, P); src = [s.rk[o][t] for t in s.sl[x]]
            for i, q in enumerate(src): W[..., q, 0, :] += s.N ** i * P * a; W[..., q, 1, :] += s.N ** i * a
            for b in (0, 1): W[:, b, :, src[0], b, :] -= F[:, b]
            for q in range(Q): W[..., q, 0, :] += s.big if q in o else -s.big
            c[z * nb:(z + 1) * nb] = -s.big * len(o)
        return B, c
    def R(s):                                                            # the fixed map: units -> state
        nb = 2 * s.kappa; rows = np.concatenate([np.repeat(x * 2 * s.P + np.arange(2 * s.P), nb) for x, _ in s.units]); k = len(rows)
        return sp.csr_matrix((np.repeat([1, -2, 1], k), (np.tile(rows, 3), np.arange(3 * k))), (s.Q * 2 * s.P, 3 * k))
    def state(s, G):                                                     # G: slots x inputs, -1 = empty
        X = np.zeros((s.Q, 2, s.P, G.shape[1]), np.int64); q, i = np.nonzero(G >= 0)
        for b in (0, 1): X[q, b, s.keys[b][G[q, i]], i] = 1
        return X.reshape(-1, G.shape[1])
    def move(s, G, lay):                                                 # what the slots must hold after the layer
        H = np.full_like(G, -1); find = {tuple(l): k for k, l in zip(*lay)}
        for i in range(G.shape[1]):
            o = tuple(np.flatnonzero(G[:, i] >= 0))
            for x in range(s.Q):
                l = tuple(G[s.rk[o][t], i] for t in s.sl[x])
                if min(l) >= 0: H[x, i] = find.get(l, -1)
        return H

mul = lambda B, X: (B.astype(np.float64) @ X).round().astype(np.int64)    # exact: all numbers stay below 2^53

def hard(m, P, rng):
    """squares of side w = floor(sqrt P) of keys go into single first keys"""
    a, b = np.arange(m) // P, np.arange(m) % P; w = math.isqrt(P); o = np.lexsort((b, a, b // w, a // w)); pi = np.empty(m, int); pi[o] = np.arange(m); return pi

def ands(m, rng):                                                        # F = 1: the first inputs are distinct
    k = rng.permutation(m); i = rng.permutation(m); j = np.where(rng.random(m) < .5, i, rng.integers(0, m, m)); return k, np.stack([i, j], 1)

if __name__ == "__main__":
    f = open(sys.argv[1], "w"); f.write("kind,m,active,renamed,tables,P,state_neurons,relu_units,layers,layers_without_tables,max_weight,inputs,state_checks,state_errors,gates_fired,merged,seconds\n")
    jobs = [("perm", m, 1, 0, T, n, mg) for m, T, n, mg in ((1000, 20, 0, 1), (4096, 20, 0, 1), (16384, 10, 0, 1), (65536, 6, 4000, 0), (262144, 4, 2000, 0), (1048576, 3, 1000, 0))]
    jobs += [("perm", m, 2, 0, T, 500, mg) for m, T, mg in ((1000, 10, 1), (4096, 10, 1), (16384, 6, 0), (65536, 4, 0))]
    jobs += [("hard", m, 1, ren, T, n, mg) for m, T, n, mg in ((4096, 10, 0, 1), (16384, 10, 0, 1), (65536, 6, 4000, 0)) for ren in (0, 1)]
    jobs += [("and", m, 2, 0, T, 400, mg) for m, T, mg in ((400, 6, 1), (1000, 6, 0), (4096, 5, 0), (16384, 4, 0))]
    for kind, m, v, ren, steps, nin, merged in jobs:
        t0 = time.time(); rng = np.random.default_rng([m, v, len(kind)]); P = math.isqrt(m - 1) + 1; r1 = 2 if kind == "and" else 1
        name = rng.permutation(m) if ren else np.arange(m); keys = (name // P, name % P)
        lays = []
        for t in range(steps):
            if kind == "and": lays.append(ands(m, rng))
            else:
                pi = hard(m, P, rng) if kind == "hard" and t % 2 == 0 else rng.permutation(m); lays.append((pi, np.arange(m)[:, None]))
        for kappa in (2, 3, 4):
            net = Net(m, v, r1, P, keys, kappa); W = [net.layer(*l) for l in lays]; miss = sum(w is None for w in W)
            if miss == 0: break
            print(kind, m, v, "renamed" if ren else "", "kappa", kappa, "layers without tables:", miss, "of", steps, flush=True)
        rowhead = [kind, m, v, ren, kappa, P, net.Q * 2 * P, 3 * len(net.units) * 4 * P * kappa, steps, miss]
        if miss: row = [*rowhead, "", 0, 0, "", "", 0, round(time.time() - t0, 1)]
        else:
            if v == 1: ids = np.arange(-1, m) if nin == 0 else np.r_[-1, rng.integers(0, m, nin)]; G = ids[None]
            else:                                                        # sets of 0, 1 or 2 features in random slots; for "and" half of them are planted
                G = np.full((net.Q, nin), -1); back = [dict(zip(l[0], l[1])) for l in lays]
                for i in range(nin):
                    l = [int(x) for x in rng.choice(m, 2, replace=False)][:int(rng.choice([0, 1, 2, 2, 2]))]
                    if kind == "and" and i % 2 == 0:                     # an AND gate that fires at stage t, traced back through copies
                        while True:
                            t = int(rng.integers(steps)); g = int(rng.integers(m)); l = [int(x) for x in back[t][g]]
                            if l[0] == l[1]: continue
                            for u in range(t - 1, -1, -1):
                                pre = [back[u][x] for x in l]
                                if any(p[0] != p[1] for p in pre): l = None; break
                                l = [int(p[0]) for p in pre]
                            if l is not None: break
                    for x, q in zip(l, rng.permutation(net.Q)): G[q, i] = x
            R = net.R(); mw = max(int(abs(B).max()) for B, _ in W); err = fired = checks = 0
            shift = lambda y, c: np.concatenate([np.maximum(y + c[:, None] + e, 0) for e in (1, 0, -1)])
            if merged: Wm = [W[0][0]] + [(R.T @ B.T).T for B, _ in W[1:]]; mw = max(int(abs(B).max()) for B in Wm)
            for g in np.array_split(G, max(1, G.shape[1] // 500), axis=1):
                X, h = net.state(g), None
                for t, (B, c) in enumerate(W):
                    h = shift(mul(Wm[t], X if t == 0 else h) if merged else mul(B, X if t == 0 else R @ h), c)
                    if kind == "and": S = lays[t][1]; two = dict(zip(lays[t][0], S[:, 0] != S[:, 1]))
                    g = np.where(g >= 0, lays[t][0][g], -1) if v == 1 else net.move(g, lays[t])
                    err += int((R @ h != net.state(g)).any(0).sum()); checks += g.shape[1]
                    if kind == "and": fired += int(sum(two[x] for x in g[g >= 0]))
            row = [*rowhead, mw, G.shape[1], checks, err, fired if kind == "and" else "", merged, round(time.time() - t0, 1)]
        f.write(",".join(map(str, row)) + "\n"); f.flush(); print(row, flush=True)
