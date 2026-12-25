"""Theorem H, positive part, run as an actual network: two ReLU layers per stacked step.

Builds the two integer weight matrices of the construction in formal/SuperGap/DepthUpper.lean (address digits only,
v slots), with weights in {-1,0,1}, and applies them with plain matrix products and max(x,0). No shortcut uses the
answer. A fresh random permutation is used in every step. The state after every step is compared with the exact one.
usage: python two_layer.py out.csv
"""
import sys, math, time
import numpy as np

def bits(x): return max(1, int(x - 1).bit_length())

def best_shape(m):
    """Split m <= A*q to make the widest layer small: state A+q, middle (bits(A)+bits(q)+2)*q, per slot."""
    best = None
    for q in range(1, int(2 * math.sqrt(m)) + 2):
        A = -(-m // q)
        w = max(A + q, (bits(A) + bits(q) + 2) * q)
        if best is None or w < best[0]: best = (w, A, q)
    return best

def layers(f, A, q):
    """One slot. State: one-hot of j//q (A units), then one-hot of j%q (q units)."""
    m = len(f); la, lb = bits(A), bits(q); j = np.arange(m)
    digs = [(f // q, A, la), (f % q, q, lb)]
    W1, W2, b2 = [], [], []
    col = 0; mid = sum((l + 1) * q for _, _, l in digs); off = 0
    for dig, size, l in digs:
        rows = np.zeros(((l + 1) * q, A + q), np.float32)
        for o in range(l + 1):
            bit = np.ones(m, bool) if o == l else ((dig >> o) & 1).astype(bool)
            jj = j[bit]; rows[o * q + jj % q, jj // q] = 1
            rows[o * q + np.arange(q), A + np.arange(q)] += 1
        W1.append(rows)
        k = np.arange(size); back = np.zeros((size, mid), np.float32); ones = np.zeros(size)
        for o in range(l + 1):
            kb = np.ones(size, bool) if o == l else ((k >> o) & 1).astype(bool)
            back[:, off + o * q: off + (o + 1) * q] = np.where(kb, 1, -1)[:, None]; ones += kb
        W2.append(back); b2.append(1 - ones); off += (l + 1) * q
    return np.vstack(W1), np.vstack(W2), np.concatenate(b2).astype(np.float32)

def state(J, A, q):
    X = np.zeros((A + q, len(J)), np.float32); on = np.flatnonzero(J >= 0)
    X[J[on] // q, on] = 1; X[A + J[on] % q, on] = 1
    return X

if __name__ == "__main__":
    out = open(sys.argv[1], "w"); out.write("m,v,address_A,address_q,state_neurons,middle_neurons,widest_layer,max_abs_weight,max_abs_bias,steps,inputs,state_errors,seconds\n")
    for m, v, steps, T in [(1000, 1, 10, 0), (1024, 1, 10, 0), (1024, 2, 10, 5000), (4096, 1, 10, 0), (4096, 2, 10, 5000), (16384, 1, 10, 0),
                           (16384, 2, 10, 5000), (65536, 1, 10, 0), (65536, 3, 10, 4000), (262144, 2, 10, 2000), (1048576, 1, 10, 4000), (1048576, 2, 10, 2000)]:
        t0 = time.time(); rng = np.random.default_rng(m + v); w, A, q = best_shape(m)
        # T = 0: every feature. Otherwise T random inputs; with v > 1 about one slot in ten is left empty.
        S = np.arange(m)[None] if T == 0 else np.array([rng.choice(m, v, replace=False) for _ in range(T)]).T
        if v > 1: S = np.where(rng.random(S.shape) < .1, -1, S)
        X = [None] * v; err = 0; mw = mb = 0
        batches = np.array_split(np.arange(S.shape[1]), max(1, S.shape[1] // 2048))
        fs = [rng.permutation(m) for _ in range(steps)]
        cur = [[state(S[r][b], A, q) for b in batches] for r in range(v)]; J = S.copy()
        for f in fs:
            W1, W2, b2 = layers(f, A, q); mw = max(mw, abs(W1).max(), abs(W2).max()); mb = max(mb, 1, abs(b2).max())
            J = np.where(J >= 0, f[J], -1)
            for r in range(v):                       # slots do not interact: the full matrix is block diagonal
                for i, b in enumerate(batches):
                    Y = np.maximum(W1 @ cur[r][i] - 1, 0)
                    cur[r][i] = np.maximum(W2 @ Y + b2[:, None], 0)
                    err += int((cur[r][i] != state(J[r][b], A, q)).any(axis=0).sum())
        row = [m, v, A, q, v * W1.shape[1], v * W1.shape[0], v * max(W1.shape), int(mw), int(mb), steps, S.shape[1], err, round(time.time() - t0, 1)]
        out.write(",".join(map(str, row)) + "\n"); out.flush(); print(row, flush=True)
