"""Is the failure about existence or about search? One active feature, step x -> A relu(B x + c) + d, state of 2P numbers, P = ceil(sqrt m).
Format "keys": the two one-hot vectors of Theorem K. In it an exact step with 24P ReLU units was found for every random permutation tried
(built and checked in one_hidden.py). Format "learned": learned together with 4 permutations, as in training_study.py.
In both cases the weights of the step are then trained from scratch for 2 fresh random permutations, with h units and with input noise.
usage: python3 search_study.py OUT.csv M[,M...] SEEDS H/P[,...] NOISE[,...] [FORMATS]
"""
import os, sys, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, jax, jax.numpy as jnp
import training_study as S

def weights(key, P, n, h):
    k = jax.random.split(key); return {'W0': jax.random.normal(k[0], (P, h, n)) * np.sqrt(2 / n), 'b0': jnp.zeros((P, h)),
                                       'W1': jax.random.normal(k[1], (P, n, h)) * np.sqrt(2 / h), 'b1': jnp.zeros((P, n))}

if __name__ == "__main__":
    out = open(sys.argv[1], "w"); ms = [int(a) for a in sys.argv[2].split(",")]; seeds = int(sys.argv[3])
    out.write("m,n,h,format,noise,seed," + ",".join(f"right_{s}" for s in S.STEPS) + "," + ",".join(f"error_{s}" for s in S.STEPS) + ",loss,seconds\n")
    for m in ms:
        P = math.isqrt(m - 1) + 1; n = 2 * P
        for q in [int(a) for a in sys.argv[4].split(",")]:
            for noise in [float(a) for a in sys.argv[5].split(",")]:
                for form in (sys.argv[6].split(",") if len(sys.argv) > 6 else ("keys", "learned")):
                    for seed in range(seeds):
                        S.NOISE = noise; S.train.clear_cache(); h = q * P
                        t0 = time.time(); rng = np.random.default_rng([seed, m, h, int(100 * noise), form == "keys"])
                        k = jax.random.split(jax.random.PRNGKey(int(rng.integers(2 ** 31))), 5)
                        pi, fresh = (jnp.array([rng.permutation(m) for _ in range(c)]) for c in (4, 2))
                        if form == "keys":
                            E = np.zeros((m, n), np.float32); j = np.arange(m); E[j, j // P] = 1; E[j, P + j % P] = 1; fr = {'E': jnp.array(E)}; beta = jnp.array(0.)
                        else:
                            tr = {'E': jax.random.normal(k[0], (m, n)), 'beta': jnp.array(0.), **weights(k[1], 4, n, h)}
                            tr, _ = S.train(tr, {}, pi, k[2], "map", 1, m); fr = {'E': tr['E']}; beta = tr['beta']
                        w, l = S.train({'beta': beta, **weights(k[3], 2, n, h)}, fr, fresh, k[4], "map", 1, m)
                        ok, err = S.evaluate({**fr, **w}, fresh, "map", 1, rng)
                        row = [m, n, h, form, noise, seed, *np.round(ok, 4), *np.round(err, 4), round(float(l), 4), round(time.time() - t0, 1)]
                        out.write(",".join(map(str, row)) + "\n"); out.flush(); print(*row, flush=True)
