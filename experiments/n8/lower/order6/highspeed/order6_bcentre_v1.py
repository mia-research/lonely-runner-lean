"""Order six, high speed: how far do the b-centre instants reach?  Exact (Fraction).
Readings 1 <= b <= c <= d <= e, R = 6t.  The b-centre instants R_j = (6j + 3)/b with R_j in [1, 5] (reading 1 and b
clear there, b with margin 2/b).  Test: some R_j clears c, d and e (circDist >= 1/6).
Same samplers as order6_residual_size_v1 (regions C and D), plus region S (small offsets): b in [8, 1000],
c - b, d - b, e - b in [0, 6] log-uniform-ish.  Failures listed with offsets and ratios mod 1 (c/b, d/b, e/b)."""
import random, math
from fractions import Fraction as F
from collections import Counter
def cd(x): f = x - math.floor(x); return min(f, 1 - f)
def rat(x): return F(round(x * 10**4), 10**4)
def sample(region):
    while True:
        if region == "C": b = rat(math.exp(random.uniform(math.log(8), math.log(100))))
        elif region == "D": b = rat(math.exp(random.uniform(math.log(100), math.log(1000))))
        else: b = rat(math.exp(random.uniform(math.log(8), math.log(1000))))
        if region == "S":
            o = sorted(rat(random.uniform(0, 6)) for _ in range(3))
            c, d, e = b + o[0], b + o[1], b + o[2]
        else:
            c = rat(float(b) * math.exp(random.uniform(0, math.log(2))))
            d = rat(float(c) * math.exp(random.uniform(0, math.log(2))))
            e = rat(float(d) * math.exp(random.uniform(0, math.log(5)) * 0.9999))
        if not (b <= c <= d <= e < 5 * d): continue
        if region == "D" and not (d - b > 8): continue
        return b, c, d, e
def centres(b):
    j0 = math.ceil((b - 3) / 6); out = []
    j = max(j0, 0)
    while F(6 * j + 3) / b <= 5:
        R = F(6 * j + 3) / b
        if R >= 1: out.append(R)
        j += 1
    return out
random.seed(20261214)
for region, N in (("C", 3000), ("D", 1500), ("S", 3000)):
    ok = 0; fails = []; first = Counter()
    for _ in range(N):
        b, c, d, e = sample(region)
        hit = None
        for i, R in enumerate(centres(b)):
            if all(cd(q * R / 6) >= F(1, 6) for q in (c, d, e)): hit = i; break
        if hit is not None: ok += 1; first[min(hit, 20)] += 1
        else: fails.append((b, c, d, e))
    print(f"region {region}: {N} inputs; a b-centre instant clears c, d, e in {ok}; index of the first such centre: {sorted(first.items())}")
    for b, c, d, e in fails[:10]:
        print(f"    fail b={float(b):.3f} c-b={float(c-b):.3f} d-b={float(d-b):.3f} e-b={float(e-b):.3f} "
              f"c/b={float(c/b):.4f} d/b={float(d/b):.4f} e/b={float(e/b):.4f} (rounded)")
    if fails:
        print(f"    fails: {len(fails)}; b range [{min(float(x[0]) for x in fails):.2f}, {max(float(x[0]) for x in fails):.2f}] (rounded)")
