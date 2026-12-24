"""Every m, not only powers of two: designed code, all inputs with at most two active features, and the
size exactly as defined in the paper (square layers, every entry costs at least one bit)."""
import math
from net import *
def sums(c, S):
    E = {}; X = np.zeros((c.dim, len(S)), np.int64)
    for q, s in enumerate(S):
        for i in s:
            if i not in E: E[i] = c.enc(i)
            X[:, q] += E[i]
    return X
def main():
    rng = np.random.default_rng(7); n = 0; bad = []
    for m in list(range(2, 41)) + [63, 65, 100, 127, 129]:
        c = Code(max(1, math.ceil(math.log2(m)))); S = [()]+[(i,) for i in range(m)]+list(itertools.combinations(range(m), 2)); X = sums(c, S)
        for _ in range(2):
            pi = rng.permutation(m)
            try: ok = np.array_equal(permutation_net(pi, c)(X), sums(c, [tuple(int(pi[i]) for i in s) for s in S]))
            except Exception as e: ok = False; bad.append((m, type(e).__name__)); continue
            if not ok: bad.append((m, 'wrong'))
            n += len(S)
    print('permutation, m = 2..40, 63, 65, 100, 127, 129:', n, 'inputs,', 'all exact' if not bad else f'FAILED {bad}')
    n = 0; nb = 0
    for m in (3, 5, 6, 7, 9, 13, 21, 33, 50):
        al = list(itertools.combinations(range(m), 2)); mp = min(len(al), 2*m+1); e = [al[i] for i in rng.permutation(len(al))[:mp]]; ix = {p: t for t, p in enumerate(e)}
        c = Code(math.ceil(math.log2(m))); co = Code(math.ceil(math.log2(mp))); S = [()]+[(i,) for i in range(m)]+al
        nb += not np.array_equal(and_net(e, c, co, rng)(sums(c, S)), sums(co, [(ix[s],) if s in ix else () for s in S])); n += len(S)
    print('2-AND, m not a power of two:', n, 'inputs,', 'all exact' if not nb else f'{nb} FAILED')
    return not bad and not nb
if __name__ == '__main__': sys.exit(0 if main() else 1)
