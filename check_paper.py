"""Second check of paper/gap.tex, written from the formulas in the text (not from net.py).
Small sizes, exact integer arithmetic, every input with at most two active features."""
import itertools, math, sys
import numpy as np
sys.setrecursionlimit(10000)
rng = np.random.default_rng(20261223)
R = lambda z: np.maximum(z, 0)
bits = lambda n, L: np.array([(n >> (L-1-i)) & 1 for i in range(L)], int)
allbits = lambda r: np.array(list(itertools.product([0, 1], repeat=r)), int)
inputs = lambda m: [()] + [(i,) for i in range(m)] + list(itertools.combinations(range(m), 2))

def match(X, u, v):                                             # eq. (1)
    return R(X[:, u == 1].sum(1) - X[:, u == 0].sum(1) - u.sum() + v)
def parity(z, k):                                               # eq. (2)
    return z + 2*sum((-1)**t*R(z-t) for t in range(1, k))

def table(T, r, W, X, v):                                       # Lemma 5
    A = r if W > 2**r else min(r, max(0, round(math.log2(math.sqrt(2**r*W)))))
    B = r-A
    rho = np.stack([match(X[:, :A], bits(u, A), v) if A else v for u in range(2**A)], 1)
    sig = np.stack([match(X[:, A:], bits(g, B), v) if B else v for g in range(2**B)], 1)
    y = R(np.einsum('nu,ugj->ngj', rho, T.reshape(2**A, 2**B, W)) + sig[:, :, None] - 1)
    return y.sum(1)

def build_dict(K, V):                                           # Lemma 6, tables
    M, r = K.shape; W = V.shape[1]; Q = math.ceil(math.log2(M)); E = Q+3
    while True:
        H = rng.integers(0, 2, (Q, r)); g = (K@H.T % 2)@(1 << np.arange(Q)[::-1])
        l = np.bincount(g, minlength=2**Q)
        if (l**2).sum() <= 4*M: break
    info = {}
    for b in np.nonzero(l)[0]:
        a = math.ceil(math.log2(l[b]**2)) if l[b] > 1 else 0
        assert a <= E
        while True:
            s = rng.integers(0, 2, r+E-1); Hs = np.array([s[i:i+r] for i in range(E)])
            low = (K[g == b]@Hs.T % 2)[:, E-a:]
            if len({tuple(x) for x in low}) == l[b]: break
        info[b] = (a, s, low)
    W1 = r+3*E; T1 = np.zeros((2**Q, W1), int); T2 = np.zeros((2**E, r+W+1), int); off = 0
    for b in sorted(info, key=lambda x: -info[x][0]):
        a, s, low = info[b]; assert off % 2**a == 0
        T1[b] = np.r_[s, [0]*(E-a)+[1]*a, bits(off, E), 1]
        for x, lw, val in zip(K[g == b], low, V[g == b]):
            c = off+sum(int(z) << (a-1-i) for i, z in enumerate(lw)); assert T2[c, -1] == 0
            T2[c] = np.r_[x, val, 1]
        off += 2**a
    assert off <= 2**E
    return H, T1, T2, Q, E, r, W
def run_dict(D, X, v):                                          # Lemma 6, network
    H, T1, T2, Q, E, r, W = D
    hx = np.stack([parity(X@row, max(1, row.sum())) for row in H], 1)
    t = table(T1, Q, r+3*E, hx, v)
    s, mu, of, f1 = t[:, :r+E-1], t[:, r+E-1:r+2*E-1], t[:, r+2*E-1:r+3*E-1], t[:, -1]
    ad = np.stack([of[:, i]+parity(sum(R(mu[:, i]+s[:, i+j]+X[:, j]-2) for j in range(r)), r) for i in range(E)], 1)
    assert ad.max() <= 1
    u = table(T2, E, r+W+1, ad, f1); ka, y, f = u[:, :r], u[:, r:r+W], u[:, -1]
    d = (R(ka-X)+R(X-ka)).sum(1)
    return R(y+(f-d-1)[:, None]), R(f-d)

IRR = {1: 3, 2: 7, 3: 11, 4: 19, 5: 37, 6: 67}
def gmul(a, b, t):
    p = 0
    while b:
        if b & 1: p ^= a
        a <<= 1
        if a >> t: a ^= IRR[t]
        b >>= 1
    return p
class Designed:                                                 # Section 3
    def __init__(s, m):
        s.m = m; s.L = L = max(1, math.ceil(math.log2(m))); t = 1
        while 2**t < 4*L: t += 1
        s.t = t; s.ka = math.ceil(L/t); s.pts = range(2*s.ka-1)
        s.pairs = [(k, l) for k in range(L) for l in range(L) if k != l]
        s.C = np.array([s.code(i) for i in range(m)])
    def value(s, b, al):
        pad = np.r_[np.zeros(s.ka*s.t-s.L, int), b]; v = 0
        for z in range(s.ka): v = gmul(v, al, s.t) ^ int(''.join(map(str, pad[z*s.t:(z+1)*s.t])), 2)
        return v
    def code(s, i):
        b = bits(i, s.L); oh = np.zeros((len(s.pts), 2**s.t), int)
        for a in s.pts: oh[a, s.value(b, a)] = 1
        return np.r_[b, [(1-b[k])*b[l] for k, l in s.pairs], 1, oh.ravel()].astype(int)
    def separate(s, Z):                                         # Lemma 7
        L = s.L; B = Z[:, :L]; Q = Z[:, L:L*L]; nu = Z[:, L*L]; n2 = R(nu-1)
        pos = {p: i for i, p in enumerate(s.pairs)}
        de = np.stack([R(B[:, l]-2*R(B[:, l]-1)+n2-1) for l in range(L)], 1)
        f = np.stack([R(de[:, l]-de[:, :l].sum(1)) for l in range(L)], 1)
        a = np.stack([sum((R(2*f[:, k]+Q[:, pos[k, l]]-2) for k in range(L) if k != l), np.zeros(len(Z), int))
                      + R(B[:, l]-2*n2) for l in range(L)], 1)
        return a, B-a, nu-n2, n2
    def write(s, X, v):                                         # Lemma 8
        out = [X, np.stack([R(X[:, l]-X[:, k]) for k, l in s.pairs], 1) if s.pairs else np.zeros((len(X), 0), int), v[:, None]]
        for al in s.pts:
            M = np.array([bits(s.value(np.eye(s.L, dtype=int)[j], al), s.t) for j in range(s.L)])   # linear over GF(2)
            y = np.stack([parity(X@M[:, h], max(1, M[:, h].sum())) for h in range(s.t)], 1)
            out.append(np.stack([match(y, bits(a, s.t), v) for a in range(2**s.t)], 1))
        return np.concatenate(out, 1)

def assign(P, G):                                               # (P2)
    m = len(P); own = {}; cells = [[(t, int(P[k, 2*t]), int(P[k, 2*t+1]) % G) for t in range(3)] for k in range(m)]
    def tr(k, seen):
        for t, c in enumerate(cells[k]):
            if c not in seen:
                seen.add(c)
                if c not in own or tr(own[c][0], seen): own[c] = (k, t); return True
        return False
    return {k: t for k, t in own.values()} if all(tr(k, set()) for k in range(m)) else None
def P1(P):
    for i, j in itertools.combinations_with_replacement(range(len(P)), 2):
        bad = ((P == P[i]) | (P == P[j])).all(1); bad[[i, j]] = False
        if bad.any(): return False
    return True
def good_code(m, q, w):
    G = 1
    while q*G < 2*m: G *= 2
    assert G <= q
    while True:
        P = rng.integers(0, q, (m, w)); th = assign(P, G)
        if th is not None and P1(P): return P, th, G
def block_sum(P, S, q):
    x = np.zeros((len(S), P.shape[1], q), int)
    for n, s in enumerate(S):
        for i in s: x[n, range(P.shape[1]), P[i]] += 1
    return x
def decode(P, th, G, q, lam, x):                                # Lemma 10
    m, w = P.shape; ell = int(math.log2(q)); W = lam.shape[1]; N = len(x)
    T = np.zeros((3, q, G, 1+w*ell+W), int)
    for k in range(m):
        c = (th[k], P[k, 2*th[k]], P[k, 2*th[k]+1] % G); assert T[c][0] == 0
        T[c] = np.concatenate([[1]]+[bits(int(P[k, b]), ell) for b in range(w)]+[lam[k]])
    u = R(x-1); f = R(x-u-(np.cumsum(x, 2)-x)); s = x-f; so = R(s-f)
    vf, vs = f[:, 0].sum(1), s[:, 0].sum(1); bt = np.array([bits(p, ell) for p in range(q)])
    ph, sg = np.einsum('nbp,pj->nbj', f, bt), np.einsum('nbp,pj->nbj', s, bt)
    pm = np.zeros((q, G), int); pm[np.arange(q), np.arange(q) % G] = 1; eps, words = [], []
    for t, al, be in itertools.product(range(3), 'fs', 'fs'):
        A, B = (f if al == 'f' else so)[:, 2*t], (f if be == 'f' else so)[:, 2*t+1]
        y = R(np.einsum('np,pgz->ngz', A, T[t])+(B@pm)[:, :, None]-1).sum(1)
        ka = y[:, 1:1+w*ell].reshape(N, w, ell)
        mf = R(vf[:, None]-(R(ka-ph)+R(ph-ka)).sum(2)); ms = R(vs[:, None]-(R(ka-sg)+R(sg-ka)).sum(2))
        h = mf+ms-R(mf+ms-1); h[:, 2*t] = (mf if al == 'f' else ms)[:, 2*t]; h[:, 2*t+1] = (mf if be == 'f' else ms)[:, 2*t+1]
        eps.append(R(y[:, 0]+h.sum(1)-w)); words.append(y[:, 1+w*ell:])
    return np.stack(eps, 1), np.stack(words, 1)
def write_blocks(word, v, q, w):
    ell = int(math.log2(q))
    return np.stack([np.stack([match(word[:, b*ell:(b+1)*ell], bits(p, ell), v) for p in range(q)], 1) for b in range(w)], 1)

def random_pairs(m, k):
    allp = list(itertools.combinations(range(m), 2)); return [allp[i] for i in rng.permutation(len(allp))[:k]]
def main():
    for k in range(1, 14): assert (parity(np.arange(k+1), k) == np.arange(k+1) % 2).all()
    n = 0
    for r in range(1, 9):
        for W in (1, 3, 7, 20):
            T = rng.integers(0, 2, (2**r, W)); X = allbits(r)
            for v in (0, 1): assert (table(T, r, W, X, np.full(len(X), v)) == T*v).all(); n += len(X)
    print('Lemma 5  table                     ', n, 'inputs exact')
    n = 0
    for r, M, W in [(4, 2, 3), (6, 17, 4), (8, 60, 5), (8, 255, 3), (9, 100, 6)]:
        for _ in range(4):
            idx = rng.choice(2**r, M, replace=False); X = allbits(r); V = rng.integers(0, 2, (M, W)); D = build_dict(X[idx], V)
            want = np.zeros((2**r, W), int); want[idx] = V; fl = np.zeros(2**r, int); fl[idx] = 1
            for v in (0, 1):
                o, f = run_dict(D, X, np.full(2**r, v)); assert (o == want*v).all() and (f == fl*v).all(); n += 2**r
    print('Lemma 6  dictionary                ', n, 'inputs exact')
    n7 = n8 = n1 = n1b = 0
    for m in (2, 3, 5, 8, 17, 33, 64, 100):
        c = Designed(m); S = inputs(m); L = c.L; Z = np.array([c.C[list(s)].sum(0) for s in S]).astype(int)
        a, b, va, vb = c.separate(Z)
        for reg, val, h in ((a, va, 0), (b, vb, 1)):
            assert (reg == [bits(s[h], L) if len(s) > h else np.zeros(L, int) for s in S]).all() and (val == [len(s) > h for s in S]).all()
        n7 += len(S)
        X = np.array([bits(i, L) for i in range(m)]); one = np.ones(m, int)
        assert (c.write(X, one) == c.C).all() and not c.write(0*X, 0*one).any(); n8 += m+1
        O = c.C[:, L*L+1:]; G = Z[:, L*L+1:]@O.T; mem = np.array([[k in s for k in range(m)] for s in S])
        assert G[mem].min() >= 2*c.ka-1 and G[~mem].max() <= 2*(c.ka-1)
        for _ in range(3):
            pi = rng.permutation(m); T = np.zeros((2**L, L), int); T[:m] = [bits(int(p), L) for p in pi]
            out = c.write(table(T, L, L, a, va), va)+c.write(table(T, L, L, b, vb), vb)
            assert (out == [c.C[[pi[i] for i in s]].sum(0) for s in S]).all(); n1 += len(S)
        mp = min(m, m*(m-1)//2)
        if mp >= 2 and m <= 2*mp:
            e = random_pairs(m, mp); c2 = Designed(mp); K = np.array([np.r_[bits(i, L), bits(j, L)] for i, j in e])
            y, f = run_dict(build_dict(K, np.array([bits(t, c2.L) for t in range(mp)])), np.concatenate([a, b], 1), vb)
            ix = {p: t for t, p in enumerate(e)}
            assert (c2.write(y, f) == [c2.C[ix[s]] if s in ix else 0*c2.C[0] for s in S]).all(); n1b += len(S)
    print('Lemma 7  separation                ', n7, 'inputs exact, linear readout margins hold')
    print('Lemma 8  writing                   ', n8, 'inputs exact')
    print('Theorem 1 permutation end to end   ', n1, 'inputs exact')
    print('Theorem 1 2-AND end to end         ', n1b, 'inputs exact')
    n2a = n2b = 0
    for m, q, w in [(4, 4, 7), (8, 8, 7), (12, 8, 7), (16, 8, 7), (24, 16, 7), (32, 16, 7), (48, 32, 8), (64, 32, 8)]:
        assert math.sqrt(m*math.log2(m)) <= q <= m
        S = inputs(m); size = np.array([len(s) for s in S]); ell = int(math.log2(q)); L = math.ceil(math.log2(m))
        for rep in range(4):
            P, th, G = good_code(m, q, w); x = block_sum(P, S, q); pi = rng.permutation(m)
            Q = P if rep % 2 else rng.integers(0, q, (m, w))
            lam = np.array([np.concatenate([bits(int(Q[pi[k], b]), ell) for b in range(w)]) for k in range(m)])
            eps, wd = decode(P, th, G, q, lam, x); assert set(np.unique(eps)) <= {0, 1} and (eps.sum(1) == size).all()
            out = sum(write_blocks(wd[:, g], eps[:, g], q, w) for g in range(12))
            assert (out == block_sum(Q, [[pi[i] for i in s] for s in S], q)).all(); n2a += len(S)
            mp = min(m, m*(m-1)//2); e = random_pairs(m, mp); qp = 2**int(math.log2(mp)); Q2 = rng.integers(0, qp, (mp, w))
            eps, wd = decode(P, th, G, q, np.array([bits(k, L) for k in range(m)]), x)
            e1 = R(eps-(np.cumsum(eps, 1)-eps)); e2 = eps-e1
            pair = np.concatenate([R(wd+z[:, :, None]-1).sum(1) for z in (e1, e2)], 1); lq = int(math.log2(qp))
            val = np.array([np.concatenate([bits(int(Q2[t, b]), lq) for b in range(w)]) for t in range(mp)])
            K = np.array([np.r_[bits(i, L), bits(j, L)] for i, j in e]+[np.r_[bits(j, L), bits(i, L)] for i, j in e])
            y, f = run_dict(build_dict(K, np.r_[val, val]), pair, e2.sum(1)); ix = {p: t for t, p in enumerate(e)}
            assert (write_blocks(y, f, qp, w) == block_sum(Q2, [[ix[s]] if s in ix else [] for s in S], qp)).all(); n2b += len(S)
    print('Lemma 10 + Theorem 2(a) end to end ', n2a, 'inputs exact')
    print('Lemma 10 + Theorem 2(b) end to end ', n2b, 'inputs exact')
main()
