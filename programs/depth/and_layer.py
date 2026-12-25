"""Theorem J, run as an actual network: one layer of AND gates in two ReLU layers.

Builds the two integer weight matrices of formal/SuperGap/AndUpper.lean (fan-in 2, at most v = 2 active features, F = 1, address digits
only) and applies them with matrix products and max(x,0). Each stage is a random layer of m gates: a copy or an AND of two features.
After every stage all state neurons are compared with the exact state, and the active set with the gates' definition.
Patterns of more than v taken slots are left out: they cannot occur.
usage: python and_layer.py out.csv
"""
import sys, time, itertools
import numpy as np, scipy.sparse as sp

def nb(x): return max(1, int(x - 1).bit_length())
V = 2; Q = V * V                                           # slot (t0,t1) = t0*V+t1
PAT = [frozenset(c) for r in range(V + 1) for c in itertools.combinations(range(Q), r)]
def rank(o):                                               # injective list of v slots that contains o
    return sorted(o) + [P for P in range(Q) if P not in o][:V - len(o)]

def shape(m):
    best = None
    for q in range(1, int(m ** .5) + 1):
        A = -(-m // q); L = nb(A) + nb(q)
        w = max(Q * (A + q + 2 * L + 1), Q * len(PAT) * q * (1 + 4 * L))
        if best is None or w < best[0]: best = (w, A, q)
    return best[1:]

def bits(j, A, q):                                         # all table bits of features j, shape (L, len j)
    a, b = j // q, j % q
    return np.array([(a >> o) & 1 for o in range(nb(A))] + [(b >> o) & 1 for o in range(nb(q))], np.int64)

def network(first_of, second, A, q):
    """gate k has inputs first_of[k], second[k]; first_of is a permutation (F = 1)."""
    m = len(first_of); L = nb(A) + nb(q); ns = A + q + 2 * L + 1; nk = 1 + 4 * L
    gate = np.empty(m, int); gate[first_of] = np.arange(m)  # the gate whose first input is j
    j = np.arange(m); Bk = bits(gate, A, q); Bl = bits(second[gate], A, q)
    rows, cols = [j % q * nk], [j // q]                     # entry "nothing"
    for th in range(L):
        rows.append(j % q * nk + 1 + 2 * th + Bk[th]); cols.append(j // q)
        rows.append(j % q * nk + 1 + 2 * L + 2 * th + Bl[th]); cols.append(j // q)
    T = sp.csr_matrix((np.ones(m * (1 + 2 * L), np.int32), (np.concatenate(rows), np.concatenate(cols))), (q * nk, ns))
    one = sp.csr_matrix((np.ones(q * nk, np.int32), (np.arange(q * nk), A + np.repeat(np.arange(q), nk))), (q * nk, ns))
    mr = (np.arange(q)[:, None] * nk + 1 + 2 * L + np.arange(2 * L)).ravel(); mc = np.tile(A + q + np.arange(2 * L), q)
    mark = sp.csr_matrix((-np.ones(len(mr), np.int32), (mr, mc)), (q * nk, ns))
    occ = sp.csr_matrix((np.ones(q * nk, np.int32), (np.arange(q * nk), np.full(q * nk, ns - 1))), (q * nk, ns))
    blocks, b1 = [], []
    for s in range(Q):
        for o in PAT:
            rk = rank(o); P0, P1 = rk[s // V], rk[s % V]
            line = [occ if P in o else -occ for P in range(Q)]
            line[P0] = line[P0] + T + one; line[P1] = line[P1] + mark
            blocks.append(line); b1.append(np.full(q * nk, -len(o) - 1))
    W1 = sp.bmat(blocks, format='csr')
    # layer 2, one slot: target content x against table entry
    C = np.zeros((ns, nk), np.int32); C[:, 0] = 1; C[:, 1 + 2 * L:] = -1; b2 = np.zeros(ns, int)
    for z in range(A):
        for th in range(nb(A)): C[z, 1 + 2 * th + ((z >> th) & 1)] = 1
        b2[z] = -nb(A)
    for z in range(q):
        for th in range(nb(q)): C[A + z, 1 + 2 * (nb(A) + th) + ((z >> th) & 1)] = 1
        b2[A + z] = -nb(q)
    for e in range(2 * L): C[A + q + e, 1 + e] = 1; b2[A + q + e] = -1
    one_slot = sp.kron(np.ones((1, len(PAT) * q), np.int32), sp.csr_matrix(C), format='csr')
    W2 = sp.block_diag([one_slot] * Q, format='csr')
    return W1, np.concatenate(b1), W2, np.tile(b2, Q)

def state(g, A, q):                                         # g: slots x inputs, -1 for empty
    L = nb(A) + nb(q); ns = A + q + 2 * L + 1; X = np.zeros((Q * ns, g.shape[1]), np.int32)
    for P in range(Q):
        on = np.flatnonzero(g[P] >= 0); f = g[P, on]; B = bits(f, A, q)
        X[P * ns + f // q, on] = 1; X[P * ns + A + f % q, on] = 1; X[P * ns + ns - 1, on] = 1
        for th in range(L): X[P * ns + A + q + 2 * th + B[th], on] = 1
    return X

def decode(X, A, q):
    L = nb(A) + nb(q); ns = A + q + 2 * L + 1; g = np.full((Q, X.shape[1]), -1)
    for P in range(Q):
        B = X[P * ns:(P + 1) * ns]; on = B[-1] == 1
        g[P, on] = B[:A].argmax(0)[on] * q + B[A:A + q].argmax(0)[on]
    return g

if __name__ == "__main__":
    out = open(sys.argv[1], "w"); out.write("m,state_neurons,middle_neurons,widest_layer,max_abs_weight,max_abs_bias,stages,inputs,and_gates_fired,state_errors,set_errors,seconds\n")
    for m, N in [(1000, 600), (4096, 600), (16384, 400), (65536, 200)]:
        t0 = time.time(); rng = np.random.default_rng(m); A, q = shape(m); S = 6
        layers = []
        for _ in range(S):
            a = rng.permutation(m); b = np.where(rng.random(m) < .5, a, (a + rng.integers(1, m, m)) % m); layers.append((a, b))
        g = np.full((Q, N), -1)
        for i in range(N):
            if i % 3 == 0:                                  # any set of at most 2 features, in any slots
                F = rng.choice(m, rng.integers(0, 3), replace=False)
            else:                                           # planted: an AND gate that fires at stage t, traced back through copies
                t = rng.integers(0, S); a, b = layers[t]; k = rng.choice(np.flatnonzero(a != b)); F = np.array([a[k], b[k]])
                while t > 0 and all(layers[t - 1][0][F] == layers[t - 1][1][F]): t -= 1; F = layers[t][0][F]
            g[rng.choice(Q, len(F), replace=False), i] = F
        X = state(g, A, q); A_ = [set(c[c >= 0]) for c in g.T]; es = el = fired = 0; mw = mb = 0
        for a, b in layers:
            W1, b1, W2, b2 = network(a, b, A, q)
            mw = max(mw, abs(W1).max(), abs(W2).max()); mb = max(mb, abs(b1).max(), abs(b2).max())
            Y = np.maximum(W1 @ X + b1[:, None], 0); X = np.maximum(W2 @ Y + b2[:, None], 0)
            g = decode(X, A, q); es += int((state(g, A, q) != X).any(0).sum())
            inv = np.empty(m, int); inv[a] = np.arange(m)
            new = [{int(inv[x]) for x in s if b[inv[x]] in s} for s in A_]
            fired += sum(a[k] != b[k] for s in new for k in s)
            got = [sorted(c[c >= 0]) for c in g.T]; el += sum(sorted(s) != h for s, h in zip(new, got)); A_ = new
        row = [m, W1.shape[1], W1.shape[0], max(W1.shape), int(mw), int(mb), S, N, int(fired), es, el, round(time.time() - t0, 1)]
        out.write(",".join(map(str, row)) + "\n"); out.flush(); print(row, flush=True)
