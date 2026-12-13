"""Exact grid plus one add-on (owner, 2026-12-14: 1, 1.1, 3, 4, 5, 6 -- the add-on takes laps to separate).
Subject's grid readings h q_i, q_i nonzero mod 6, are clear at every t = (6m +- 1)/(6h) (occupancy_iff, one
subject).  The add-on reading x = r h is clear at t = (6m + s)/(6h), s = +-1, iff dist(r (6m + s)/6, Z) >= 1/6,
i.e. dist(r m + s r/6, Z) >= 1/6.  Claim tested: if r is not an integer divisible by 6, the first such m satisfies
m <= M(r) := max(1, ceil(1/(3 rho))), rho = dist(r, Z) (rho = 0: m = 0 works).  Argument: the bad arc
(-1/6, 1/6) has length 1/3; if rho >= 1/3 two consecutive points cannot both lie in it; if rho < 1/3 the orbit
steps by rho < 2/3 in one direction, so it cannot jump the good arc and leaves the bad arc within
ceil(1/(3 rho)) steps.  Test: every r = a/q, q <= Qmax, 0 < a <= 30 q, branch s = +1 only (one branch suffices).
Exact (Fraction)."""
import math, sys
from fractions import Fraction as F
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
Qmax = int(sys.argv[1]) if len(sys.argv) > 1 else 60
tested = viol = excl = 0; worst = (0, None)
for q in range(1, Qmax + 1):
    for a in range(1, 30 * q + 1):
        if math.gcd(a, q) != 1: continue
        r = F(a, q)
        if r.denominator == 1 and r.numerator % 6 == 0: excl += 1; continue
        rho = dist(r)
        M = 0 if rho == 0 else max(1, math.ceil(1 / (3 * rho)))
        m = 0
        while dist(r * m + r / 6) < F(1, 6): m += 1
        tested += 1
        if m > M: viol += 1; print("VIOLATION r =", r, "m =", m, "bound", M)
        if rho > 0 and m * rho > worst[0]: worst = (m * rho, r)
print("r = a/q, q <= %d, 0 < r <= 30: %d tested, %d excluded (integer, divisible by 6), %d violations of m <= max(1, ceil(1/(3 rho)))" % (Qmax, tested, excl, viol))
print("largest m * rho:", worst[0], "at r =", worst[1])
