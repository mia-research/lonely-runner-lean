"""Orders 5 and 8: exact check of the unit-residue local theorem (external note 'Phi-n unit-residue
local bridge', owner-supplied 2026-12-12) on every complete-residue grid of small integers.

Grid: n distinct positive integers q_1 < ... < q_n, all residues mod n, q_n <= QMAX, gcd of the
differences 1. For each subject s, readings K_j = |q_j - q_s|. Checks:
  (a) exactly phi(n) readings are units mod n (with multiplicity);
  (b) case 1 (some unit residue r absent among the K_j mod n): with u = -r^{-1} mod n, at t = u/n no
      reading is at fraction (n-1)/n, and at t* = u/n + 1/(2 n^2 K_max) every fraction lies strictly
      inside (1/n, (n-1)/n);
  (c) case 2 (every unit residue once): at t = 1/n exactly one reading is at 1/n and one at (n-1)/n,
      all others strictly inside; at t = (n-1)/n the same two readings with sides swapped.
Exact Fractions.
"""
from fractions import Fraction as F
import itertools, math, sys

def phi(n):
    return sum(1 for k in range(1, n) if math.gcd(k, n) == 1)

def check(n, QMAX):
    units = [k for k in range(1, n) if math.gcd(k, n) == 1]
    bad = 0; c1 = c2 = 0; grids = 0
    for q in itertools.combinations(range(1, QMAX + 1), n):
        if len({x % n for x in q}) != n:
            continue
        if math.gcd(*[x - q[0] for x in q[1:]]) != 1:
            continue
        grids += 1
        for s in range(n):
            K = [abs(q[j] - q[s]) for j in range(n) if j != s]
            if sum(1 for k in K if math.gcd(k, n) == 1) != phi(n):
                bad += 1; continue
            res = {k % n for k in K}
            missing = [r for r in units if r not in res]
            fr = lambda t: [(k * t) % 1 for k in K]
            if missing:
                c1 += 1
                r = missing[0]
                u = (-pow(r, -1, n)) % n
                if any(f == F(n - 1, n) for f in fr(F(u, n))):
                    bad += 1; continue
                ts = F(u, n) + F(1, 2 * n * n * max(K))
                if not all(F(1, n) < f < F(n - 1, n) for f in fr(ts)):
                    bad += 1
            else:
                c2 += 1
                a, b = fr(F(1, n)), fr(F(n - 1, n))
                lo = [j for j, f in enumerate(a) if f == F(1, n)]
                up = [j for j, f in enumerate(a) if f == F(n - 1, n)]
                lo2 = [j for j, f in enumerate(b) if f == F(1, n)]
                up2 = [j for j, f in enumerate(b) if f == F(n - 1, n)]
                inner = all(F(1, n) < f < F(n - 1, n) for j, f in enumerate(a) if j not in lo + up)
                if not (len(lo) == 1 and len(up) == 1 and lo2 == up and up2 == lo and inner):
                    bad += 1
    print(f"n={n}, q <= {QMAX}: {grids} grids, {grids * n} subject cases; case 1: {c1}, case 2: {c2}; "
          f"failures: {bad}")

check(5, 16)
check(8, 14)
