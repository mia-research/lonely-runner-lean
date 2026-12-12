"""Two outcome objects of the same cascade, computed at order n = 5 and n = 8 (exact Fractions).

Subject readings normalised by their minimum: 1 = x_1 <= x_2 <= ... <= x_{n-1} (ranks 1..n-1).
R = n * d_min * t. Reading x has phase p = x R mod n; clear iff 1 <= p <= n-1 (threshold 1/n).
Cascade: R = 1; while some reading is blocked, R = largest exit (n j + 1)/x among the blockers.

Object O14 (order-eight E369/E802 catalogue): 'no move', or (window, opener rank), window
  W0 = [1, n-1], W1 = [n+1, 2n-1], ...; opener = rank(s) whose exit is the final R (a set if tied).
  Allowed combinations: 1 + (n-2) [ranks 2..n-1 in W0] + (n-1) [ranks 1..n-1 in W1] = 2n - 2.
Object O27 (order-five note's edge alphabet, first window only): at the landing, each of ranks
  2..n-1 is at an exit edge (p = 1), an entry edge (p = n-1) or neither. Note convention: if no
  move, record 'start' and the entry set only (2^(n-2)); if R > 1, the exit set is nonempty
  (3^(n-2) - 2^(n-2)). Total 3^(n-2). Full convention (exits also recorded at R = 1): 2*3^(n-2) - 2^(n-2).
Usage: python3 outcome_objects_n5_n8_v1.py
"""
import random
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from math import floor

def cascade(xs, n, cap=100000):
    R = F(1); moves = 0; opener = None
    while True:
        exits = []
        for i, x in enumerate(xs):
            p = (x * R) % n
            if p < 1 or p > n - 1:
                j = floor((x * R + 1) / n)
                exits.append((F(n * j + 1) / x, i))
        if not exits:
            return R, moves, opener
        E = max(e for e, _ in exits)
        opener = frozenset(i + 1 for e, i in exits if e == E)
        R = E; moves += 1
        if moves > cap:
            raise RuntimeError("cap")

def objects(xs, n):
    R, moves, opener = cascade(xs, n)
    w = int(R // n)
    o14 = 'no move' if moves == 0 else (f"W{w}", tuple(sorted(opener)))
    ph = [(x * R) % n for x in xs]
    ex = tuple(i + 1 for i in range(1, len(xs)) if ph[i] == 1)
    en = tuple(i + 1 for i in range(1, len(xs)) if ph[i] == n - 1)
    if w != 0:
        o27n = o27f = ('outside W0',)
    elif moves == 0:
        o27n = ('start', en); o27f = ('start', ex, en)
    else:
        o27n = o27f = ('E', ex, 'I', en)
    return o14, o27n, o27f, R, moves

def run(name, n, gen):
    c14 = Counter(); c27n = Counter(); c27f = Counter(); maxR = F(0); maxm = 0; N = 0; ties = 0
    for xs in gen:
        N += 1
        o14, o27n, o27f, R, m = objects(xs, n)
        c14[o14] += 1; c27n[o27n] += 1; c27f[o27f] += 1
        if o14 != 'no move' and len(o14[1]) > 1: ties += 1
        maxR = max(maxR, R); maxm = max(maxm, m)
    print(f"== n={n} {name}: inputs {N}, largest landing R {maxR} = {float(maxR):.6f}, most moves {maxm}")
    w0 = sorted(k for k in c14 if k != 'no move' and k[0] == 'W0')
    w1 = sorted(k for k in c14 if k != 'no move' and k[0] != 'W0')
    print(f"   O14 classes seen: {len(c14)} (allowed untied: {2*n-2}); no move {c14['no move']}; tied openers {ties}")
    print("     W0:", {k[1]: c14[k] for k in w0})
    print("     W1+:", {k: c14[k] for k in w1})
    print(f"   O27 signatures seen, note convention: {len([k for k in c27n if k[0] != 'outside W0'])} of {3**(n-2)}; "
          f"full convention: {len([k for k in c27f if k[0] != 'outside W0'])} of {2*3**(n-2) - 2**(n-2)}; outside W0: {c27n[('outside W0',)]}")
    return c14, c27n

def ints(n, top):
    for c in combinations(range(2, top + 1), n - 2):
        yield (F(1),) + tuple(F(x) for x in c)

def rand_int(n, top, draws, seed):
    rng = random.Random(seed)
    for _ in range(draws):
        yield (F(1),) + tuple(sorted(F(rng.randint(2, top)) for _ in range(n - 2)))

def rand_rat(n, top, den, draws, seed):
    rng = random.Random(seed)
    for _ in range(draws):
        yield (F(1),) + tuple(sorted(F(rng.randint(den + 1, top * den), den) for _ in range(n - 2)))

if __name__ == '__main__':
    print("order-five note's three constructed rows (expect E sets {c},{d},{c,d}; I {b,d},{b,c},{b}; R 21/20):")
    for xs in [(1, F(80, 21), F(40, 7), F(60, 7)), (1, F(80, 21), F(60, 7), F(220, 21)), (1, F(80, 21), F(40, 7), F(220, 21))]:
        print("  ", [str(x) for x in xs], objects(tuple(F(x) for x in xs), 5)[1:4])
    print("order-five note's adversary at eps = 1/100 (expect word dcb, R = 6/(16/9+eps)):",
          objects((F(1), F(16, 9) + F(1, 100), F(8, 3) + F(1, 100), F(4) + F(1, 100)), 5)[3], F(6) / (F(16, 9) + F(1, 100)))
    run("all integers 2 <= b < c < d <= 40", 5, ints(5, 40))
    run("random rationals, denominator 20, readings <= 40, 30000 draws", 5, rand_rat(5, 40, 20, 30000, 1))
    run("random integers 2..60 with repeats, 60000 draws", 8, rand_int(8, 60, 60000, 2))
    run("random rationals, denominator 12, readings <= 40, 30000 draws", 8, rand_rat(8, 40, 12, 30000, 3))
    run("all integers 2 <= x2 < ... < x7 <= 16", 8, ints(8, 16))
