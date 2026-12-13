"""Order six, the open high-speed regions of ORDER6_PLAN_v4 §3, sized exactly (Fraction).

Readings 1 <= b <= c <= d <= e in units of the slowest; R = 6t; reading q clear at R iff qR mod 6 in [1, 5].
Regions sampled (rational inputs, denominator 10^4, b and the ratios log-uniform):
  C: 8 < b < 100, c/b, d/c in [1, 2], e/d in [1, 5).
  D: 100 <= b <= 1000, d - b > 8, c/b, d/c in [1, 2], e/d in [1, 5).
Reported per input, exactly:
  first lonely R (the cascade's landing, by isolated_of_lonely);
  T5: a common clear piece of {1, b, c, d} of length >= 2/d inside [1, 5]  (then exists_clear_before_six settles e);
  T11: the same inside [1, 5] or [7, 11].
Exceptions to T11 are listed with c - b, d - b, c/b, d/c."""
import random, math
from fractions import Fraction as F
from collections import Counter

def clear(q, lo, hi):
    out = []; k = math.floor((lo * q - 5) / 6)
    while True:
        a = F(6 * k + 1) / q; z = F(6 * k + 5) / q
        if a > hi: break
        a2, z2 = max(a, lo), min(z, hi)
        if a2 <= z2: out.append((a2, z2))
        k += 1
    return out
def inter(A, B):
    out = []; i = j = 0
    while i < len(A) and j < len(B):
        lo = max(A[i][0], B[j][0]); hi = min(A[i][1], B[j][1])
        if lo <= hi: out.append((lo, hi))
        if A[i][1] < B[j][1]: i += 1
        else: j += 1
    return out
def common(qs, lo, hi):
    cur = [(F(lo), F(hi))]
    for q in sorted(qs, reverse=True):
        cur = inter(cur, clear(q, lo, hi))
        if not cur: break
    return cur
def first_lonely(rs):
    lo = F(1)
    while True:
        S = common(rs, lo, lo + 6)
        if S: return S[0][0]
        lo += 6
def rat(x): return F(round(x * 10**4), 10**4)
def sample(region):
    while True:
        if region == "C": b = rat(math.exp(random.uniform(math.log(8), math.log(100))))
        else: b = rat(math.exp(random.uniform(math.log(100), math.log(1000))))
        c = rat(float(b) * math.exp(random.uniform(0, math.log(2))))
        d = rat(float(c) * math.exp(random.uniform(0, math.log(2))))
        e = rat(float(d) * math.exp(random.uniform(0, math.log(5)) * 0.9999))
        if not (b <= c <= d <= e < 5 * d): continue
        if region == "C" and not (8 < b < 100): continue
        if region == "D" and not (d - b > 8): continue
        return b, c, d, e
random.seed(20261214)
for region, Nn in (("C", 4000), ("D", 1500)):
    land = Counter(); t5 = t11 = 0; exc = []
    for _ in range(Nn):
        b, c, d, e = sample(region)
        R = first_lonely([F(1), b, c, d, e])
        land[min(int(R), 12)] += 1
        P5 = [p for p in common([F(1), b, c, d], 1, 5) if p[1] - p[0] >= 2 / d]
        P11 = P5 or [p for p in common([F(1), b, c, d], 7, 11) if p[1] - p[0] >= 2 / d]
        t5 += bool(P5); t11 += bool(P11)
        if not P11: exc.append((b, c, d, e, R))
    print(f"region {region}: {Nn} inputs; first lonely R by floor: {sorted(land.items())}")
    print(f"  T5 holds {t5}, T11 holds {t11}, neither {Nn - t11}")
    for b, c, d, e, R in exc[:12]:
        print(f"    b={float(b):.4f} c-b={float(c-b):.4f} d-b={float(d-b):.4f} c/b={float(c/b):.4f} d/c={float(d/c):.4f} first R={float(R):.4f} (decimals rounded)")
    if exc:
        print("  exceptions: c-b in [%.3f, %.3f], d-b in [%.3f, %.3f] (rounded)" % (
            min(float(x[1]-x[0]) for x in exc), max(float(x[1]-x[0]) for x in exc),
            min(float(x[2]-x[0]) for x in exc), max(float(x[2]-x[0]) for x in exc)))
