"""Perturb E319's supremum vertex (log line 10753) into nearby cells: each reading 2..7 moved by an
independent rational offset in [-d, d], d = 10^-4, 10^-5, 10^-6; seed fixed. Reports landings past R = 7
and their O14 class. Exact Fractions."""
import random
from outcome_objects_n5_n8_v1 import *
V = (F(1), F(16715503, 7123545), F(47, 15), F(726761, 173745), F(47, 9), F(15463, 2673), F(2209, 297))
rng = random.Random(20261212)
for d in (4, 5, 6):
    c = Counter(); ex = None; maxR = F(0)
    for _ in range(4000):
        xs = (F(1),) + tuple(sorted(x + F(rng.randint(-1000, 1000), 1000 * 10 ** d) for x in V[1:]))
        o14, o27n, o27f, R, m = objects(xs, 8)
        maxR = max(maxR, R)
        if o14 != 'no move' and o14[0] != 'W0':
            c[o14] += 1
            if ex is None: ex = ([str(x) for x in xs], str(R), m)
    print(f"offset <= 10^-{d}: 4000 draws, past the gate {sum(c.values())}, classes {dict(c)}, largest R {float(maxR):.6f}")
    if ex: print("   example", ex)
