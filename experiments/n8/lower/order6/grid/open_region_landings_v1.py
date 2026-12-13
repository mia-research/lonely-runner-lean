"""Exact cascade landings (lap_chamber_lp_v1.trace, Fraction) on the sampled open-region tuples of
five_plus_one_v1.sample (same seeds as five_plus_one_v2): largest R, largest (R - 1) * b, and the setter of the
last move.  Exact on these samples only."""
import sys, random
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
from five_plus_one_v1 import sample
for region in ("gap1", "gap2", "gap3"):
    rng = random.Random(1); rows = []
    for _ in range(150):
        A = sample(region, rng)
        if region == 'gap2' and (A[3] - A[1] <= 8 or A[4] >= 5 * A[3]): continue
        if A[4] >= 5 * A[3]: continue
        R, w, _ = trace(A, 6); rows.append((A, R, w))
    Rs = [R for A, R, w in rows]
    worst = max(rows, key=lambda r: (r[1] - 1) * r[0][1])
    setters = {}
    for A, R, w in rows:
        key = "gate" if not w else "reading %d" % w[-1][0]
        setters[key] = setters.get(key, 0) + 1
    print("%s: %d tuples; max R = %s (%.4f); max (R - 1) b = %.4f at b = %.3f; R = 1 in %d; moves max %d; last setter %s" % (
        region, len(rows), max(Rs), float(max(Rs)), float((worst[1] - 1) * worst[0][1]), float(worst[0][1]),
        sum(1 for R in Rs if R == 1), max(len(w) for A, R, w in rows), dict(sorted(setters.items()))))
