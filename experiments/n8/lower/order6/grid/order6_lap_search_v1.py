"""Order six: maximise the first-isolation lap count laps = R/6 by local search (search only;
landings exact rationals, readings rounded to denominator 10^6 so they stay small).
Starts: the E1066 witness, the best of order6_lap_count_v1, and 300 random near-AP / ratio<=2 seeds.
Step size shrinks from 3% to 0.01%."""
import random
from fractions import Fraction as F
from order6_lap_count_v1 import land

pr = random.Random(7)
def q6(x): return F(round(x * 10**6), 10**6)
def norm(r):
    r = sorted(r); return [x / r[0] for x in r]

def climb(r, steps=3000):
    cur = [q6(x) for x in norm(r)]; curR = land(cur)[0] or F(0)
    for s in range(steps):
        sz = 0.03 * (0.0001 / 0.03) ** (s / steps)
        cand = [F(1)] + [q6(max(1.0, float(x) * (1 + pr.uniform(-sz, sz)))) for x in cur[1:]]
        cand = sorted(cand)
        if len(set(cand)) < 5: continue
        R, mv = land(cand)
        if R is not None and R >= curR: cur, curR = cand, R
    return curR, cur

starts = [[1, 2, 615 / 212, 805 / 212, 996 / 199], [1, 2.42202, 2.90827, 3.81322, 5.01922]]
for _ in range(150): starts.append([1] + [k + pr.uniform(-0.6, 0.6) for k in (2, 3, 4, 5)])
for _ in range(150):
    v = [1.0]
    for _ in range(4): v.append(v[-1] * pr.uniform(1, 2))
    starts.append(v)
res = []
for i, s in enumerate(starts):
    R, r = climb(s, 3000 if i < 2 else 600)
    res.append((R, r, i))
res.sort(key=lambda x: -x[0])
Rs = [float(x[0]) for x in res]
print(f"starts {len(res)}; final R: max {Rs[0]:.5f} (laps {Rs[0]/6:.5f}); share with R >= 7: "
      f"{sum(x >= 7 for x in Rs)/len(Rs):.3f}; R >= 8.5: {sum(x >= 8.5 for x in Rs)/len(Rs):.3f}; R >= 11: {sum(x >= 11 for x in Rs)}")
for R, r, i in res[:12]:
    mv = land(r)[1]
    print(f"  start {i:>3}: R = {float(R):.6f} (laps {float(R)/6:.5f}), {mv} moves, readings {[round(float(x), 5) for x in r]}")
