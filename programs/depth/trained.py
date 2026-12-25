"""Do trained networks show the gap between one and two ReLU layers per step? (toy, one active feature)

Stage 1 learns a format phi = relu(E) of m features on n neurons together with the steps for P permutations.
Stage 2 freezes the format and trains only the weights of a step for fresh random permutations.
A step has depth 1 or 2, width n everywhere, ReLU after every layer, and must return the same format.
Reported for the fresh permutations: share of features sent to the right nearest format vector after 1, 2, 3 and 10 steps in a row.
usage: python trained.py out.csv [weak]      (weak: the first set-up tried, with less pull to the format, less noise and shorter training)
"""
import sys, time, functools
import numpy as np, jax, jax.numpy as jnp
PULL = 10.                                       # weight of the exact return to the format

def step(w, x, depth):                          # w: dict of arrays with leading axis = permutation
    for l in range(depth):
        x = jax.nn.relu(jnp.einsum('pjn,pkn->pjk', x, w[f'W{l}']) + w[f'b{l}'][:, None, :])
    return x

def fmt(E):
    f = jax.nn.relu(E); return f / jnp.sqrt((f ** 2).sum(1).mean() + 1e-9)

def logits(y, f, beta):
    return -jnp.exp(beta) * ((y ** 2).sum(-1, keepdims=True) - 2 * y @ f.T + (f ** 2).sum(1))

def loss(tr, fr, pi, key, depth, noise):
    p = {**fr, **tr}; f = fmt(p['E']); P, m = pi.shape
    x = jnp.broadcast_to(f, (P,) + f.shape); x = x + noise * jax.random.normal(key, x.shape) / jnp.sqrt(f.shape[1])
    y = step(p, x, depth)
    ce = -jnp.take_along_axis(jax.nn.log_softmax(logits(y, f, p['beta'])), pi[..., None], -1).mean()
    return ce + PULL * ((y - f[pi]) ** 2).sum(-1).mean()

@functools.partial(jax.jit, static_argnums=(5, 6, 7))
def train(tr, fr, pi, key, lr, depth, noise, T):
    m0 = jax.tree.map(jnp.zeros_like, tr)
    def body(c, t):
        tr, a, b, key = c; key, k = jax.random.split(key)
        l, g = jax.value_and_grad(loss)(tr, fr, pi, k, depth, noise)
        a = jax.tree.map(lambda u, v: .9 * u + .1 * v, a, g); b = jax.tree.map(lambda u, v: .999 * u + .001 * v * v, b, g)
        h = lr * jnp.minimum(1., (t + 1) / 100) * .5 * (1 + jnp.cos(jnp.pi * t / T))
        tr = jax.tree.map(lambda w, u, v: w - h * (u / (1 - .9 ** (t + 1))) / (jnp.sqrt(v / (1 - .999 ** (t + 1))) + 1e-8), tr, a, b)
        return (tr, a, b, key), l
    (tr, *_), ls = jax.lax.scan(body, (tr, m0, m0, key), jnp.arange(T)); return tr, ls[-1]

def weights(key, P, n, depth):
    w = {}
    for l in range(depth):
        key, k = jax.random.split(key); w[f'W{l}'] = jax.random.normal(k, (P, n, n)) * np.sqrt(2 / n); w[f'b{l}'] = jnp.zeros((P, n))
    return w

def evaluate(p, pi, depth, rng):
    f = fmt(p['E']); P, m = pi.shape
    near = lambda y: np.asarray(jnp.argmax(logits(y, f, 0.), -1))
    one = (near(step(p, jnp.broadcast_to(f, (P,) + f.shape), depth)) == np.asarray(pi)).mean()
    ok = np.zeros(10)
    for _ in range(5):
        x, j = f[None], np.arange(m)
        for t, i in enumerate(rng.integers(0, P, 10)):
            q = {k: v[i:i + 1] for k, v in p.items() if k[0] in 'Wb' and k != 'beta'}
            x = step(q, x, depth); j = np.asarray(pi)[i][j]; ok[t] += (near(x)[0] == j).mean() / 5
    return one, ok[1], ok[2], ok[9]

if __name__ == "__main__":
    out = open(sys.argv[1], "w"); out.write("m,n,depth,seed,trained_one_step,fresh_one_step,fresh_two_steps,fresh_three_steps,fresh_ten_steps,loss,seconds\n")
    weak = "weak" in sys.argv[2:]; PULL = 1. if weak else 10.
    T1, T2, P, noise = (3000, 3000, 4, .1) if weak else (6000, 6000, 4, .3)
    for m, ns, seeds in [(256, (16, 24, 32, 48, 64, 96, 128) if weak else (24, 32, 48, 64, 96, 128), 2)]:
        for n in ns:
            for depth in (1, 2):
                for seed in range(seeds):
                    t0 = time.time(); rng = np.random.default_rng(seed); key = jax.random.PRNGKey(1000 * n + 10 * depth + seed)
                    k = jax.random.split(key, 5)
                    pi = jnp.array([rng.permutation(m) for _ in range(P)]); fresh = jnp.array([rng.permutation(m) for _ in range(P)])
                    tr = {'E': jax.random.normal(k[0], (m, n)), 'beta': jnp.array(1.), **weights(k[1], P, n, depth)}
                    tr, _ = train(tr, {}, pi, k[2], 3e-3, depth, noise, T1); a = evaluate(tr, pi, depth, rng)
                    fr = {'E': tr['E']}; w = {'beta': tr['beta'], **weights(k[3], P, n, depth)}
                    w, l = train(w, fr, fresh, k[4], 3e-3, depth, noise, T2); b = evaluate({**fr, **w}, fresh, depth, rng)
                    row = [m, n, depth, seed, round(float(a[0]), 4), *[round(float(u), 4) for u in b], round(float(l), 4), round(time.time() - t0, 1)]
                    out.write(",".join(map(str, row)) + "\n"); out.flush(); print(row, flush=True)
