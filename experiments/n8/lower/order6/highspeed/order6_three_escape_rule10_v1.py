"""Rule 10 for order6_three_escape_cert_v1: features of the inputs with no certificate.  Exact (Fraction) except
the printed decimals.  Per failure: lattice size (instants in [1/6, 5/6], best phi), and the least pairwise gap among
c, d, e.  Classes: lattice <= 15 instants or not; least gap < 1/2 or not."""
import random, math
from fractions import Fraction as F
from collections import Counter
exec(open("order6_three_escape_cert_v1.py").read().rsplit("random.seed(20261214)", 1)[0].split('"""', 2)[2])
random.seed(20261214)
rows = []
for region, N in (("C", 600), ("D", 300), ("S", 600)):
    S = [sample(region) for _ in range(N)]
    for x in S:
        if cert(*x) is None: rows.append((region, x))
feat = Counter()
for region, (b, c, d, e) in rows:
    lat = max(math.floor((5 * b - p) / 6) - max(math.ceil((b - p) / 6), 0) + 1 for p in PHIS)
    gap = min(d - c, e - d, e - c)
    small_lat = lat <= 15
    close = gap < F(1, 2)
    feat[(region, "lattice<=15" if small_lat else "lattice>15", "gap<1/2" if close else "gap>=1/2")] += 1
    print(f"{region} b={float(b):.3f} lattice instants {lat} least gap among c,d,e {float(gap):.4f} (rounded)")
print("classes:", sorted(feat.items()))
