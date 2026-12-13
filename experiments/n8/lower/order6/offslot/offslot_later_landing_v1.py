"""Later landings of the off runner, exact (Fraction), order six.  Subject 5 + delta in 1,2,3,4,5,5 + delta;
readings delta and k + delta, k = 1..4; T* = 1/(6 delta); tau = t mod 1 (the core {1,2,3,4} repeats every unit).
At t = T* + D the reading k + delta reads k t + 1/6 + eta with eta = delta D, so the subject is lonely iff
  frac(k tau + eta) <= 2/3 for k = 1..4   (and delta t <= 5/6).
The off runner's own anchor set A = {tau : frac(k tau) <= 2/3, k = 1..4} (eta = 0); computed exactly here.
Prediction (the off runner's next anchor): with tau* = frac(T*), D0 = the cyclic distance from tau* to the next point of A.
Checks: (1) A as intervals; (2) for delta = p/m < 1/2 (m <= 40) and delta = 1/m (m <= 200): T - T* <= D0, and
T - T* = D0 when tau* in A (both 0); the setter at T; (3) for m = 5 mod 6, T - T* = 2m/(3(4m + 1)) exactly."""
import math
from fractions import Fraction as F
from collections import Counter
exec(open("offslot_single_v1.py").read().split("def show")[0].split('"""', 2)[2])
def frac(x): return x - math.floor(x)
K = (1, 2, 3, 4)
def inA(tau): return all(frac(k * tau) <= F(2, 3) for k in K)
cands = sorted({F(j, k) for k in K for j in range(0, k + 1)} | {F(j, k) + F(2, 3 * k) for k in K for j in range(0, k)})
comps = []
pts = sorted(set(c for c in cands if 0 <= c <= 1))
for i in range(len(pts) - 1):
    a, b = pts[i], pts[i + 1]; mid = (a + b) / 2
    if inA(mid): comps.append((a, b))
iso = [p for p in pts if inA(p) and not any(a <= p <= b for a, b in comps)]
print("(1) A in [0,1): intervals", [(str(a), str(b)) for a, b in comps], "isolated points", [str(p) for p in iso])
def next_A(tau):
    for D in sorted({F(0)} | {frac(c - tau) for c in cands}):
        if inA(frac(tau + D)): return D
def landing(d):
    ds = [d] + [k + d for k in K]; return first_lonely(ds, 6 / d + 3)
viol = []; cnt = Counter(); setters = Counter()
cases = [F(p, m) for m in range(2, 41) for p in range(1, m) if math.gcd(p, m) == 1 and F(p, m) < F(1, 2)] + [F(1, m) for m in range(41, 201)]
for d in cases:
    Ts = 1 / (6 * d); tau = frac(Ts); D0 = next_A(tau); T = landing(d); D = T - Ts
    st = [str(x) for x in [d] + [k + d for k in K] if cd(x * T) == F(1, 6)]
    key = "T=T*" if D == 0 else ("T-T* < D0" if D < D0 else ("T-T* = D0" if D == D0 else "T-T* > D0"))
    cnt[key] += 1
    if D > D0: viol.append((d, D, D0))
    if D > 0: setters[tuple(st)] += 1
print(f"(2) {len(cases)} cases: {dict(cnt)}; violations of T - T* <= D0: {[(str(a), str(b), str(c)) for a, b, c in viol[:10]]}")
print("    setters at later landings:", setters.most_common(8))
bad = [m for m in range(5, 201, 6) if landing(F(1, m)) - F(m, 6) != F(2 * m, 3 * (4 * m + 1))]
print(f"(3) m = 5 mod 6, m <= 200: T - T* = 2m/(3(4m+1)) fails for {bad}")
print("(4) refined rule: the isolated points 1/3, 2/3 of A are equality points and are lost once eta > 0;")
print("    the trajectory enters the next interval of A, whose left edge has moved to c - eta/4 (reading 4 + delta binds):")
print("    tau* not in A, c = 1/2 if tau* < 1/2 else 1:  predicted T - T* = 4(c - tau*)/(4 + delta)")
ok = 0; bad = []; n4 = 0
for d in cases:
    Ts = 1 / (6 * d); tau = frac(Ts)
    if inA(tau): continue
    n4 += 1; c = F(1, 2) if tau < F(1, 2) else F(1)
    pred = 4 * (c - tau) / (4 + d); T = landing(d)
    if T - Ts == pred: ok += 1
    else: bad.append((d, T - Ts, pred))
print(f"    {n4} cases with tau* not in A: rule exact in {ok}; failures {[(str(a), str(b), str(c)) for a, b, c in bad[:12]]}")
four = sum(1 for d in cases if not inA(frac(1 / (6 * d)))
           and [x for x in [d] + [k + d for k in K] if cd(x * landing(d)) == F(1, 6)] == [4 + d])
print(f"(5) later landings whose only reading at the 1/6 edge is 4 + delta: {four} of {n4}")
