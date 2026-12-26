"""What does training find? Three kinds of step, all with a learned format of m features on n numbers.
  one   x -> relu(W x + b)                  one ReLU layer, the state is the output of the ReLU layer
  two   x -> relu(W2 relu(W1 x + b1) + b2)  two ReLU layers, the state is the output of the second one
  map   x -> A relu(B x + c) + d            one ReLU layer of n units, then a linear map (as in an MLP block)
"map" and "two" have the same number of weights at the same n, "one" has half as many.
Stage 1 learns the format together with 4 permutations. Stage 2 freezes the format and trains only the weights for 2 fresh random
permutations. Then steps are run in a row, drawn at random from the 2 fresh ones, from a clean start, without repair in between.
A run counts as a success if at least 99% of the features are read correctly (nearest format vector) after 100 steps.
For v = 2 a state is the sum of two format vectors, and both features must be read correctly.
During the first half of the training the ReLUs leak a little (slope 0.1, going down to 0), so that units that are off at the start can still learn.
usage: python3 training_study.py OUT.csv M[,M...] V SEEDS N/SQRT(M)[,...]
"""
import sys, time, functools
import numpy as np, jax, jax.numpy as jnp
PULL, NOISE, T, LR, LEAK, KINDS, STEPS = 10., .3, 6000, 3e-3, .1, ("one", "two", "map"), (1, 3, 10, 30, 100)

act = lambda x, s: jnp.maximum(x, s * x)          # ReLU for s = 0

def step(w, x, kind, s=0.):                          # leading axis: permutation
    mul = lambda x, W, b: jnp.matmul(x, jnp.swapaxes(W, 1, 2)) + b[:, None, :]
    y = act(mul(x, w['W0'], w['b0']), s)
    if kind == "one": return y
    y = mul(y, w['W1'], w['b1']); return act(y, s) if kind == "two" else y

def fmt(E, kind):
    f = E if kind == "map" else jax.nn.relu(E); return f / jnp.sqrt((f ** 2).sum(1).mean() + 1e-9)

def logits(y, f): return 2 * y @ f.T - (f ** 2).sum(1)      # nearest vector for v = 1

def loss(tr, fr, pi, key, kind, v, B, leak=0.):
    p = {**fr, **tr}; f = fmt(p['E'], kind); P, m = pi.shape; k1, k2 = jax.random.split(key)
    if v == 1: s = jnp.arange(m)[:, None]
    else:
        i = jax.random.randint(k2, (B,), 0, m); s = jnp.stack([i, (i + jax.random.randint(k1, (B,), 1, m)) % m], 1)
    x = f[s].sum(1); x = jnp.broadcast_to(x, (P,) + x.shape); x = x + NOISE * jax.random.normal(key, x.shape) / jnp.sqrt(f.shape[1])
    y = step(p, x, kind, leak); t = pi[:, s]
    ls = jax.nn.log_softmax(jnp.exp(p['beta']) * logits(y, f))
    ce = -jnp.take_along_axis(ls, t, -1).mean()
    return ce + PULL * ((y - f[t].sum(2)) ** 2).sum(-1).mean()

@functools.partial(jax.jit, static_argnums=(4, 5, 6))
def train(tr, fr, pi, key, kind, v, B):
    m0 = jax.tree.map(jnp.zeros_like, tr)
    def body(c, t):
        tr, a, b, key = c; key, k = jax.random.split(key)
        l, g = jax.value_and_grad(loss)(tr, fr, pi, k, kind, v, B, LEAK * jnp.maximum(0., 1 - 2 * t / T))
        a = jax.tree.map(lambda u, w: .9 * u + .1 * w, a, g); b = jax.tree.map(lambda u, w: .999 * u + .001 * w * w, b, g)
        h = LR * jnp.minimum(1., (t + 1) / 100) * .5 * (1 + jnp.cos(jnp.pi * t / T))
        tr = jax.tree.map(lambda w, u, z: w - h * (u / (1 - .9 ** (t + 1))) / (jnp.sqrt(z / (1 - .999 ** (t + 1))) + 1e-8), tr, a, b)
        return (tr, a, b, key), l
    (tr, *_), ls = jax.lax.scan(body, (tr, m0, m0, key), jnp.arange(T)); return tr, ls[-1]

def weights(key, P, n, kind):
    w = {}
    for l in range(1 if kind == "one" else 2):
        key, k = jax.random.split(key); w[f'W{l}'] = jax.random.normal(k, (P, n, n)) * np.sqrt(2 / n); w[f'b{l}'] = jnp.zeros((P, n))
    return w

def evaluate(p, pi, kind, v, rng, runs=5):
    f = fmt(p['E'], kind); P, m = pi.shape; pi = np.asarray(pi); ok = np.zeros(len(STEPS)); err = np.zeros(len(STEPS))
    for _ in range(runs):
        s = np.arange(m)[:, None] if v == 1 else np.stack([rng.choice(m, 2, replace=False) for _ in range(500)])
        x = f[s].sum(1)[None]
        for t, i in enumerate(rng.integers(0, P, max(STEPS))):
            x = step({k: u[i:i + 1] for k, u in p.items() if k[0] in 'Wb' and k != 'beta'}, x, kind); s = pi[i][s]
            if t + 1 in STEPS:
                top = np.asarray(jax.lax.top_k(logits(x[0], f), v)[1]); k = STEPS.index(t + 1)
                ok[k] += (np.sort(top, 1) == np.sort(s, 1)).all(1).mean() / runs
                err[k] += float(jnp.sqrt(((x[0] - f[s].sum(1)) ** 2).sum(-1).mean())) / runs
    return ok, err

if __name__ == "__main__":
    out = open(sys.argv[1], "w"); ms = [int(a) for a in sys.argv[2].split(",")]; v = int(sys.argv[3]); seeds = int(sys.argv[4])
    ratios = [float(a) for a in sys.argv[5].split(",")]
    out.write("m,v,n,kind,seed," + ",".join(f"right_{s}" for s in STEPS) + "," + ",".join(f"error_{s}" for s in STEPS) + ",loss,seconds\n")
    for m in ms:
        for q in ratios:
            n = round(q * m ** .5)
            for kind in KINDS:
                for seed in range(seeds):
                    t0 = time.time(); rng = np.random.default_rng([seed, m, n, KINDS.index(kind), v])
                    k = jax.random.split(jax.random.PRNGKey(int(rng.integers(2 ** 31))), 5)
                    pi, fresh = (jnp.array([rng.permutation(m) for _ in range(P)]) for P in (4, 2))
                    tr = {'E': jax.random.normal(k[0], (m, n)), 'beta': jnp.array(0.), **weights(k[1], 4, n, kind)}
                    tr, _ = train(tr, {}, pi, k[2], kind, v, m)
                    fr = {'E': tr['E']}; w = {'beta': tr['beta'], **weights(k[3], 2, n, kind)}
                    w, l = train(w, fr, fresh, k[4], kind, v, m); ok, err = evaluate({**fr, **w}, fresh, kind, v, rng)
                    row = [m, v, n, kind, seed, *np.round(ok, 4), *np.round(err, 4), round(float(l), 4), round(time.time() - t0, 1)]
                    out.write(",".join(map(str, row)) + "\n"); out.flush(); print(*row, flush=True)
