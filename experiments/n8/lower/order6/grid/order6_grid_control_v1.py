"""Control for order6_grid_proximity_v1: exact phi(6) grids (integer speeds, pairwise distinct
mod 6).  Checks the instrument (dg at the grid's unit time T = 1/6 must be 0) and compares each
runner's cascade landing with the grid's unit time.  R = 6 T d_min, so T = 1/6 is R = d_min."""
import random
from fractions import Fraction as F
from order6_grid_proximity_v1 import dg, landing
prng = random.Random(7)
first = later = 0
rows = []
for k in range(40):
    cls = list(range(6)); prng.shuffle(cls)
    a = sorted(6 * prng.randint(0, 6) + c for c in cls)
    a = [x + 6 * j + 50 for j, x in enumerate(a)]
    d0 = float(dg([1 / 6], [float(x) for x in a])[0])
    for i in range(6):
        rd = [F(abs(a[j] - a[i])) for j in range(6) if j != i]
        R, m = landing(rd)
        Tl = R / (6 * m); first += Tl == F(1, 6); later += Tl > F(1, 6)
        rows.append((k, i, d0, str(m), str(R), str(Tl), float(dg([float(Tl)], [float(x) for x in a])[0])))
print("grid#, runner, dg(1/6), d_min, landing R, landing T, dg(landing T)")
for r in rows: print(*r)
print(f"runners {len(rows)}: landing T == 1/6 (the grid's unit time): {first};  T > 1/6: {later};"
      f"  T < 1/6: {len(rows) - first - later};  max dg(1/6) over grids {max(r[2] for r in rows):.3g}")
d = [r[6] for r in rows]; T6 = [float(F(r[5])) * 6 for r in rows]
print(f"dg at landing over all {len(rows)} runners: min {min(d):.4f} max {max(d):.4f};"
      f"  6T at landing (1 = the grid's unit time): min {min(T6):.4f} max {max(T6):.4f}")
