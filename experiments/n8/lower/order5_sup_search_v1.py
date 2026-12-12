"""Order 5: search for large cascade landings R* (exploratory hill climb; every reported value is
recomputed exactly with Fractions and checked against the brute-force first lonely instant).
Objective: R*(b, c, d) for readings 1 <= b <= c <= d (units of d_min), cascade of order5_word_map_v1."""
from fractions import Fraction as F
import random
from order5_word_map_v1 import cascade, first_lonely_R

def Rstar(t):
    b, c, d = sorted(t)
    if b < 1:
        return None
    R, word = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
    return R, word

random.seed(505)
best = []
for start in range(400):
    t = [F(random.randint(100, 1500), 100) for _ in range(3)]
    t = [max(x, F(1)) for x in t]
    cur = Rstar(t)
    step = F(1, 4)
    while step > F(1, 10**7):
        improved = False
        for _ in range(60):
            i = random.randrange(3)
            u = list(t)
            u[i] = u[i] + step * random.choice((-1, 1)) * random.randint(1, 3)
            r = Rstar(u)
            if r is not None and r[0] > cur[0]:
                t, cur, improved = u, r, True
        if not improved:
            step /= 3
    best.append((cur[0], sorted(t), cur[1]))
best.sort(key=lambda x: -x[0])
print("top landings (exact; brute-force check):")
seen = 0
for R, t, word in best[:25]:
    fl = first_lonely_R([F(1)] + t, R)
    w = "".join(n for n, k in word)
    laps = tuple(k for n, k in word)
    print(f"  R*={float(R):.7f} ok={fl == R} b,c,d={[float(x) for x in t]} word={w} laps={laps}")
