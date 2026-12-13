"""Order six, high speed: is NestedEscape.three_escape a certificate inside the lap budget?  Exact (Fraction).
Units t (R = 6t).  Lattice t_j = (6j + phi)/(6b), phi in {3/2, 2, ..., 9/2}: readings 1 and b clear for t in
[1/6, 5/6].  Walk of reading q: phase q t_j = q t_0 + j (q/b).  Certificate: phi, a start j0, a return time Q >= 1,
a mover m in {c, d, e}; the other two return (z = nearest integer to Q q/b, eps = |Q q/b - z|);
K = max(1, ceil(2/(6 circDist(Q m/b)))); conditions: t_{j0} >= 1/6, t_{j0 + K Q} <= 5/6, and each returning walk
clear at t_{j0} with margin 1/6 + K eps.  Then three_escape gives an instant in [1/6, 5/6] clearing 1, b, c, d, e.
Q <= QMAX.  Same samplers and seed as order6_bcentre_v1; fewer inputs."""
import random, math
from fractions import Fraction as F
from collections import Counter
exec(open("order6_bcentre_v1.py").read().split("random.seed(20261214)")[0].split('"""', 2)[2])
QMAX = 30
PHIS = [F(k, 2) for k in range(3, 10)]
def cert(b, c, d, e):
    best = None
    for phi in PHIS:
        jlo = max(math.ceil((b - phi) / 6), 0)
        jhi = math.floor((5 * b - phi) / 6)
        if jhi < jlo: continue
        for Q in range(1, QMAX + 1):
            for m in (c, d, e):
                cm = cd(Q * m / b)
                if cm == 0: continue
                K = max(1, math.ceil(F(2) / (6 * cm)))
                if K * Q > jhi - jlo: continue
                ret = [q for q in (c, d, e) if q is not m] if m is not None else []
                eps = [abs(Q * q / b - round(Q * q / b)) for q in ret]
                need = [F(1, 6) + K * x for x in eps]
                if any(nd >= F(1, 2) for nd in need): continue
                for j0 in range(jlo, jhi - K * Q + 1):
                    t0 = (6 * j0 + phi) / (6 * b)
                    if all(cd(q * t0) >= nd for q, nd in zip(ret, need)):
                        return (phi, Q, K, j0)
    return None
random.seed(20261214)
for region, N in (("C", 600), ("D", 300), ("S", 600)):
    S = [sample(region) for _ in range(N)]
    ok = 0; Qs = Counter(); fails = []
    for x in S:
        r = cert(*x)
        if r: ok += 1; Qs[r[1]] += 1
        else: fails.append(x)
    print(f"region {region}: {N} inputs; certificate found {ok}; return time Q used: {sorted(Qs.items())}")
    for b, c, d, e in fails[:8]:
        print(f"    no certificate: b={float(b):.3f} offsets {float(c-b):.3f}, {float(d-b):.3f}, {float(e-b):.3f}; "
              f"ratios {float(c/b):.4f}, {float(d/b):.4f}, {float(e/b):.4f} (rounded)")
    if fails: print(f"    total without certificate: {len(fails)}; b range [{min(float(x[0]) for x in fails):.2f}, {max(float(x[0]) for x in fails):.2f}] (rounded)")
