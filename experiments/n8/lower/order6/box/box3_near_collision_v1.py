"""Three-coordinate box, order 8, near the collision lines (E1096): exact first lonely instant of the two
runners of a close pair, with the third displaced runner anywhere.  First lonely instant = least candidate
t = (j + 1/8)/r (r a reading entering its clear band) at which every reading is clear.
Reports the landing relative to the pair window [1/(8 g), 7/(8 g)] (g the pair gap)."""
from fractions import Fraction as F
from math import floor
import random
n = 8; R = F(1, n)
def clear(x): f = x - floor(x); return R <= f <= 1 - R
def first_lonely(V, k, tmax):
    rs = [abs(V[o] - V[k]) for o in range(len(V)) if o != k]
    cands = sorted({(j + R) / r for r in rs for j in range(0, int(tmax * r) + 1)})
    for t in cands:
        if t > tmax: break
        if all(clear(r * t) for r in rs): return t
    return None
random.seed(5)
rows = []
for trial in range(1200):
    line = trial % 2
    g = F(random.randint(1, 250), 1000); a = g * F(random.randint(0, 100), 100); b = g - a
    if a > 1 or b > 1: continue
    y = F(random.randint(0, 1000), 1000)
    if line == 0:   # pair (6+d1, 7+d2) at ghost 7, third 8+d3
        V = [1, 2, 3, 4, 5, 7 - a, 7 + b, 8 + y]; P, Q = 5, 6
    else:           # pair (7+d2, 8+d3) at ghost 8, third 6+d1
        V = [1, 2, 3, 4, 5, 6 + y, 8 - a, 8 + b]; P, Q = 6, 7
    for k in (P, Q):
        t0 = first_lonely(V, k, 4 / g + 4)
        rows.append((line, k == P, g, a, b, y, t0))
none = [r for r in rows if r[6] is None]
inwin = [r for r in rows if r[6] is not None and r[6] <= 7 / (8 * r[2])]
before = [r for r in rows if r[6] is not None and r[6] < 1 / (8 * r[2])]
print(f"{len(rows)} (configuration, pair subject) cases, gap g in (0, 1/4]; no landing up to 4/g + 4: {len(none)}")
print(f"  landing before the pair window opens (impossible: the pair reading blocks): {len(before)}")
print(f"  landing inside the first pair window [1/(8g), 7/(8g)]: {len(inwin)}")
late = [r for r in rows if r[6] is not None and r[6] > 7 / (8 * r[2])]
print(f"  landing after the first window: {len(late)}")
for r in late[:15]:
    line, isP, g, a, b, y, t0 = r
    print(f"    line {line} {'P' if isP else 'Q'} g={g} a={a} b={b} third={y}: t0*g = {float(t0 * g):.4f}")
# where inside the window, in laps
import statistics
pos = [float((r[6] - 1 / (8 * r[2]))) for r in inwin]
print(f"  laps from window opening to landing: max {max(pos):.3f}, median {statistics.median(pos):.3f}")
