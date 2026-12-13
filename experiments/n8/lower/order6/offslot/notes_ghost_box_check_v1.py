"""Exact checks (Fraction) of two notes (2026-12-13): 'The ghost at six - a pacer, not a fixed safety radius' and
'Arbitrary arrangements reduce to GRID boxes - the exact dynamical remainder'.  Order six, threshold 1/6.
Note 1: speeds (1,2,3,4,5,51/10): the off runner's phase at t = 0,1,2; the table rows at 1/6, 5/6, 1, 5/3, 2
(off phase, loneliness of the off runner); first lonely instant; parity: the off phase at k + 1/6 and k + 5/6 is never 0
(k = 0..199).
Note 2: the box construction (1) for random sorted rational speed sets (n = 4..7): lifts bracket each speed, both
corners strictly increasing and positive, both corners globally isolated (all pairs >= 1/n) at t0 = 1/(n h);
the example (1,2,3,7,8,9): which runners are isolated at t = 1/6."""
import math, random
from fractions import Fraction as F
exec(open("offslot_single_v1.py").read().split("def show")[0].split('"""', 2)[2])
v = [F(k) for k in (1, 2, 3, 4, 5)] + [F(51, 10)]
print("note 1: off phase at t = 0, 1, 2:", [str((v[-1] * t) % 1) for t in (0, 1, 2)])
for t in (F(1, 6), F(5, 6), F(1), F(5, 3), F(2)):
    print(f"  t = {t}: off phase {(v[-1] * t) % 1}, core phases {sorted({str((x * t) % 1) for x in v[:5]})}, off runner lonely: {str(v[-1]) in [str(x) for x in iso_at(v, t)]}")
ds = [abs(x - v[-1]) for x in v[:5]]
print("  first lonely instant of the off runner:", first_lonely(ds, F(3)))
print("  off phase 0 at some k + 1/6 or k + 5/6, k < 200:", any((v[-1] * (k + F(u, 6))) % 1 == 0 for k in range(200) for u in (1, 5)))
random.seed(20261214); bad = 0; tot = 0
for _ in range(400):
    n = random.randint(4, 7)
    vs = sorted({F(random.randint(1, 4000), random.randint(1, 60)) for _ in range(n)})
    if len(vs) < n: continue
    vs = vs[:n]; d = min(vs[i + 1] - vs[i] for i in range(n - 1)); h = d / (n + 1); C = vs[0]
    q = [(x - C) / h for x in vs]; r = [i % n for i in range(n)]
    lo = [r[i] + n * math.floor((q[i] - r[i]) / n) for i in range(n)]; hi = [m + n for m in lo]
    Gl = [C + h * m for m in lo]; Gh = [C + h * m for m in hi]; t0 = 1 / (n * h)
    ok = all(Gl[i] <= vs[i] < Gh[i] for i in range(n)) and all(Gl[i] < Gl[i + 1] and Gh[i] < Gh[i + 1] for i in range(n - 1)) \
        and Gl[0] > 0 and all(cd((G[i] - G[j]) * t0) >= F(1, n) for G in (Gl, Gh) for i in range(n) for j in range(i))
    tot += 1; bad += (not ok)
print(f"note 2: box construction on {tot} random sets: failures {bad}")
w = [F(k) for k in (1, 2, 3, 7, 8, 9)]
print("  (1,2,3,7,8,9) isolated at t = 1/6:", [str(x) for x in iso_at(w, F(1, 6))])
