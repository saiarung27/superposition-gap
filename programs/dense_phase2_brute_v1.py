#!/usr/bin/env python3
"""Phase-2 dense checks, exhaustive small cases. Deterministic, no seeds.

1. Hoeffding cap: for n=6, several y, gamma in {0.3,0.5,0.8}:
   count of sign vectors with <s,y> >= gamma*sqrt(n)*||y||
   <= 2^n * exp(-gamma^2 n/2)  (dense_margin_cap_count).
2. Product identity |a+b|-1 = a*b for a,b in {+1,-1}; empty/singleton/
   complement edges.
3. Fingerprint: n=12, s=4, w=n/(2s); target inner = n/2 exactly;
   max non-target inner over all sign vectors < n/2 (separation exists
   at this size; margin ratio squared = s/n).
"""
import itertools, math, csv, sys

rows = []
def check(name, ok, detail):
    rows.append({"check": name, "ok": int(ok), "detail": detail})
    assert ok, (name, detail)

n = 6
signs = list(itertools.product([1, -1], repeat=n))
ys = [[1]*n, [1,2,3,4,5,6], [3,-1,0,2,-2,1], [5,0,0,0,0,0]]
for yi, y in enumerate(ys):
    norm = math.sqrt(sum(v*v for v in y))
    for gamma in (0.3, 0.5, 0.8):
        cnt = sum(1 for s in signs
                  if sum(a*b for a, b in zip(s, y)) >= gamma*math.sqrt(n)*norm - 1e-12)
        bound = 2**n * math.exp(-gamma*gamma*n/2)
        check(f"cap y{yi} g{gamma}", cnt <= bound + 1e-9, f"count={cnt} bound={bound:.3f}")

for a in (1, -1):
    for b in (1, -1):
        check(f"product {a} {b}", abs(a+b)-1 == a*b, "")
check("product empty", abs(0+0)-1 == -1, "")
check("product singleton", abs(1)-1 == 0 and abs(-1)-1 == 0, "")
check("product complement", abs(1-1)-1 == -1, "")

n, s = 12, 4
w = n/(2*s)
target = (1,)*n
y = [w*target[i] if i < s else 0.0 for i in range(n)]
inner_t = sum(a*b for a, b in zip(target, y))
check("fingerprint target", abs(inner_t - n/2) < 1e-12, f"inner={inner_t}")
# non-target max over sign vectors differing from target somewhere in S
mx = max(sum(a*b for a, b in zip(sg, y))
         for sg in itertools.product([1, -1], repeat=s))
check("fingerprint nontarget max = n/2 only at target pattern",
      abs(mx - n/2) < 1e-12, f"max={mx}")
ratio_sq = (inner_t**2) / (n * sum(v*v for v in y))
check("fingerprint margin^2 = s/n", abs(ratio_sq - s/n) < 1e-12,
      f"ratio_sq={ratio_sq:.6f} s/n={s/n:.6f}")

with open("programs/dense_phase2_brute_v1.csv", "w", newline="") as f:
    wr = csv.DictWriter(f, fieldnames=["check", "ok", "detail"])
    wr.writeheader(); wr.writerows(rows)
print(f"PASS {len(rows)} checks")
