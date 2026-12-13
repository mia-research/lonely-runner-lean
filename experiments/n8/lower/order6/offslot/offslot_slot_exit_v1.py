"""Slot exit, exact (Fraction), order six.  Arrangement 1,2,3,4,5,5 + delta; subject 5 + delta has readings
delta, 1 + delta, ..., 4 + delta.  T* = 1/(6 delta): the instant the off runner is first 1/6 ahead of runner 5.
Rule (derived in the docstring, checked here): reading delta blocks on (0, T*), so T >= T*; at T* reading k + delta
reads k/(6 delta) + 1/6, clear iff frac(k/(6 delta)) <= 2/3.  So T = T*  iff  frac(k/(6 delta)) <= 2/3 for k = 1..4.
For delta = 1/m this is  frac(k m/6) <= 2/3, k = 1..4, i.e. k m mod 6 != 5; 2m, 3m, 4m mod 6 are never 5 (2m, 4m
even; 3m in {0, 3}), so it fails iff m mod 6 = 5 (k = 1: reading 1 + delta reads (m + 1)/6, an integer).
Checks: (1) delta = 1/m, m = 2..200: T = T* exactly when m mod 6 != 5;  (2) delta = p/m, 1 <= p < m <= 40,
delta < 1/2: T = T* exactly when the frac rule holds;  (3) subject 5 (readings delta, 1, 2, 3, 4): T is the first
instant >= T* at which the integer core {1,2,3,4} is clear (its clear set has period 1: the minor return), checked
for delta = 1/m, m = 2..60."""
import math
from fractions import Fraction as F
exec(open("offslot_single_v1.py").read().split("def show")[0].split('"""', 2)[2])
def frac(x): return x - math.floor(x)
bad1 = []
for m in range(2, 201):
    d = F(1, m); ds = [d] + [k + d for k in range(1, 5)]
    T = first_lonely(ds, 2 * m + 3); Ts = 1 / (6 * d)
    if (T == Ts) != (m % 6 != 5): bad1.append(m)
print(f"(1) delta = 1/m, m = 2..200: rule 'T = T* iff m mod 6 != 5' fails for {bad1}")
bad2 = 0; n2 = 0; eqc = 0
for m in range(2, 41):
    for p in range(1, m):
        d = F(p, m)
        if math.gcd(p, m) != 1 or d >= F(1, 2): continue
        ds = [d] + [k + d for k in range(1, 5)]; Ts = 1 / (6 * d)
        T = first_lonely(ds, 6 / d + 3); rule = all(frac(k * Ts) <= F(2, 3) for k in range(1, 5))
        n2 += 1; eqc += (T == Ts); bad2 += ((T == Ts) != rule)
print(f"(2) delta = p/m < 1/2, m <= 40: {n2} cases, T = T* in {eqc}, frac rule disagrees in {bad2}")
core = [F(k) for k in (1, 2, 3, 4)]
def first_core_clear_from(t0):
    cands = sorted({t0} | {F(6 * j + 1, 6) / k for k in (1, 2, 3, 4) for j in range(math.floor(t0 * k), math.floor(t0 * k) + 8) if F(6 * j + 1, 6) / k >= t0})
    for t in cands:
        if lonely(core, t): return t
bad3 = []
for m in range(2, 61):
    d = F(1, m); T = first_lonely([d] + core, 2 * m + 3); Ts = 1 / (6 * d)
    if T != first_core_clear_from(Ts): bad3.append(m)
print(f"(3) subject 5, delta = 1/m, m = 2..60: T = first core-clear instant >= T* fails for {bad3}")
print("(4) delta = 1/m, m = 5 mod 6: T, T - T*, the readings at their 1/6 opening at T, reading 1 + delta at T*")
for m in (5, 11, 17, 23, 29):
    d = F(1, m); ds = [d] + [k + d for k in range(1, 5)]; T = first_lonely(ds, 2 * m + 3); Ts = F(m, 6)
    st = [str(x) for x in ds if cd(x * T) == F(1, 6) and (x * T - F(1, 6)).denominator == 1]
    print(f"  m={m}: T*={Ts}, T={T}, T-T*={T-Ts}; opening readings at T: {st}; reading 1+delta at T*: {(1+d)*Ts}")
