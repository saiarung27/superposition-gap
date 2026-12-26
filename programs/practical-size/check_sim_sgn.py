"""Follow-up to check_sim.py: the row "sgn v=2" there differs by about three standard errors. Same settings, new and
many more codes for both programs. The failure rate varies a lot from code to code, so the quantiles are printed too."""
import io, contextlib, numpy as np
with contextlib.redirect_stdout(io.StringIO()): import check_sim as c
n = 560
a = np.array([c.net_rate(1024, n, 40, 13, 5, 2, 400, sd, "sgn") for sd in range(1000, 1200)])
b = np.array([c.run.fail(1024, n, 40, 13, 5, 2, 1000, (sd,), "sgn")[0] for sd in range(1000, 2000)])
for name, x in (("matrices", a), ("sim.c", b)):
    print("%-8s codes %4d  mean %.4f +- %.4f  quantiles 10/50/90%%: %.3f %.3f %.3f" % (
        name, len(x), x.mean(), x.std(ddof=1) / len(x) ** .5, *np.quantile(x, (.1, .5, .9))))
print("difference %.4f, standard error %.4f" % (a.mean() - b.mean(), (a.var(ddof=1) / len(a) + b.var(ddof=1) / len(b)) ** .5))
g = np.random.default_rng(0)
print("chance that the mean of 12 codes of sim.c is 0.1329 or less: %.3f" % np.mean(g.choice(b, (100000, 12)).mean(1) <= .1329))
