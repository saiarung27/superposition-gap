"""Why do some trained steps last and others not? Growth of errors in the trained steps of training_study.py (same training, own seeds).
  gain       growth of a tiny error per step: exp of the mean log growth over 100 steps, along the clean states (x is put back on the exact
             format vector after every step, only the tiny error is carried on); below 1 errors die out, above 1 they grow
  out_from_r size of the error after one step, if an error of size r in a random direction is added to the exact format vector (format size 1)
usage: python3 gain_study.py OUT.csv M[,M...] SEEDS N/SQRT(M)[,...]
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, jax, jax.numpy as jnp
import training_study as S
RS = (0., .1, .3, .5, .7)

def gain(p, pi, kind, rng, T=100):
    f = S.fmt(p['E'], kind); m, n = f.shape; j = np.arange(m); d = rng.normal(size=(m, n)); d /= np.linalg.norm(d, axis=1, keepdims=True); tot = np.zeros(m); alive = np.ones(m, bool)
    for i in rng.integers(0, len(pi), T):
        q = {k: u[i:i + 1] for k, u in p.items() if k[0] in 'Wb' and k != 'beta'}
        d2 = np.asarray(jax.jvp(lambda x: S.step(q, x, kind), (f[j][None],), (jnp.array(d, jnp.float32)[None],))[1][0]); r = np.linalg.norm(d2, axis=1)
        tot += np.log(np.maximum(r, 1e-12)); alive &= r > 0; d = d2 / np.maximum(r, 1e-12)[:, None]; j = np.asarray(pi)[i][j]
    return float(np.exp(tot.mean() / T)), float(np.exp(tot.max() / T))

if __name__ == "__main__":
    out = open(sys.argv[1], "w"); out.write("m,n,kind,seed,right_100,gain_mean,gain_worst," + ",".join(f"out_from_{r}" for r in RS) + ",seconds\n")
    for m in [int(a) for a in sys.argv[2].split(",")]:
        for q in [float(a) for a in sys.argv[4].split(",")]:
            n = round(q * m ** .5)
            for kind in S.KINDS:
                for seed in range(int(sys.argv[3])):
                    t0 = time.time(); rng = np.random.default_rng([77, seed, m, n, S.KINDS.index(kind)]); k = jax.random.split(jax.random.PRNGKey(int(rng.integers(2 ** 31))), 5)
                    pi, fresh = (jnp.array([rng.permutation(m) for _ in range(c)]) for c in (4, 2))
                    tr = {'E': jax.random.normal(k[0], (m, n)), 'beta': jnp.array(0.), **S.weights(k[1], 4, n, kind)}
                    tr, _ = S.train(tr, {}, pi, k[2], kind, 1, m); w = {'beta': tr['beta'], **S.weights(k[3], 2, n, kind)}
                    w, _ = S.train(w, {'E': tr['E']}, fresh, k[4], kind, 1, m); p = {'E': tr['E'], **w}
                    ok, _ = S.evaluate(p, fresh, kind, 1, rng); g = gain(p, fresh, kind, rng); f = S.fmt(p['E'], kind); res = []
                    for r in RS:
                        d = rng.normal(size=(20, m, n)); d *= r / np.linalg.norm(d, axis=-1, keepdims=True); e = 0.
                        for i in range(2):
                            u = {a: b[i:i + 1] for a, b in p.items() if a[0] in 'Wb' and a != 'beta'}
                            y = S.step(u, (f[None] + jnp.array(d, jnp.float32)).reshape(1, -1, n), kind)[0].reshape(20, m, n)
                            e += float(jnp.sqrt(((y - f[fresh[i]]) ** 2).sum(-1).mean())) / 2
                        res.append(e)
                    row = [m, n, kind, seed, round(float(ok[-1]), 4), *np.round(g, 4), *np.round(res, 4), round(time.time() - t0, 1)]
                    out.write(",".join(map(str, row)) + "\n"); out.flush(); print(*row, flush=True)
