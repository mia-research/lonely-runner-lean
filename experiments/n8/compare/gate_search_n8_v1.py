"""Search for order-eight gate crossings (landing past R = 7) among random rational readings with
the fastest reading <= 9 (the range where E369's tree found crossings). Exact Fractions. Fixed seeds.
Also order five with the fastest reading <= 6. Reports the O14 classes seen past the gate."""
from outcome_objects_n5_n8_v1 import *
for n, top, den, draws, seed in [(8, 9, 24, 200000, 11), (8, 9, 60, 200000, 12), (5, 6, 60, 200000, 13), (5, 6, 240, 200000, 14)]:
    c = Counter(); ex = {}
    for xs in rand_rat(n, top, den, draws, seed):
        o14, o27n, o27f, R, m = objects(xs, n)
        if o14 != 'no move' and o14[0] != 'W0':
            c[o14] += 1; ex.setdefault(o14, (tuple(str(x) for x in xs), str(R), m))
    print(f"n={n}, readings <= {top}, denominator {den}, {draws} draws: past the gate {sum(c.values())}; classes {dict(c)}")
    for k, v in ex.items(): print("   ", k, v)
