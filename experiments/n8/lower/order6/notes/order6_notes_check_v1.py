"""Independent exact checks of two incoming order-six notes (2026-12-14), written without their verifiers.
Box: speeds (1, 2, 3, 4+a, 5+d, 6+e), a,d,e in [0,1], rho = 1/6.
A. 'subject-one atlas': eleven fixed times clear every reading of the speed-1 runner over the whole cube.
   Method: exact safe x-intervals per (base, t); masks are constant on the open pieces between breakpoints;
   check every triple of attained masks (points and open pieces) has a common time.
B. 'near-pair strip': two core-clear times u < v on the grid i/60 in [0, 5/3] with circDist(D(v-u)) >= 1/3.
   Method: UNIFORM grid of (X, w) rectangles (no adaptive bisection); a time is accepted on a rectangle only
   if all three core phases w + (X-j)u stay in one closed band [m+1/6, m+5/6] at the 4 corners (affine);
   then the exact union of D-intervals must cover the D range.  Tail (gamma <= 1/24) and the 16 gate cells.
All arithmetic Fraction."""
from fractions import Fraction as F
from math import floor, ceil
R = F(1, 6)
def clear(x): f = x - floor(x); return R <= f <= 1 - R
# ---------- A
T = [F(s) for s in "4/15 4/13 10/17 5/8 11/17 2/3 7/10 11/15 13/17 4/5 5/6".split()]
assert all(R <= t <= 1 - R for t in T)                 # inside the first safe interval [1/6, 5/6] (d_min = 1)
assert all(clear(d * t) for t in T for d in (1, 2))
def attained_masks(base):
    bps = {F(0), F(1)}
    for t in T:
        for m in range(0, ceil((base + 1) * t) + 1):
            for e in (R, 1 - R):
                x = (m + e) / t - base
                if 0 <= x <= 1: bps.add(x)
    b = sorted(bps); pts = b + [(p + q) / 2 for p, q in zip(b, b[1:])]
    return {sum(1 << i for i, t in enumerate(T) if clear((base + x) * t)) for x in pts}
M = [attained_masks(b) for b in (3, 4, 5)]
bad = [(x, y, z) for x in M[0] for y in M[1] for z in M[2] if not (x & y & z)]
print("A. distinct masks per parameter:", [len(m) for m in M], "| triples without a common time:", len(bad))
# ---------- B
U = [F(i, 60) for i in range(101)]
def robust(x0, x1, w0, w1):
    out = []
    for u in U:
        ok = True
        for j in (1, 2, 3):
            vals = [w + (x - j) * u for x in (x0, x1) for w in (w0, w1)]
            m = floor(min(vals))
            if not (min(vals) >= m + R and max(vals) <= m + 1 - R): ok = False; break
        if ok: out.append(u)
    return out
def covers(S, lo, hi):
    iv = []
    for i, u in enumerate(S):
        for v in S[i + 1:]:
            g = v - u
            for m in range(0, int(hi * g) + 1):
                a, b = max(lo, (m + F(1, 3)) / g), min(hi, (m + F(2, 3)) / g)
                if a <= b: iv.append((a, b))
    fr = lo
    for a, b in sorted(iv):
        if a > fr: return False
        fr = max(fr, b)
        if fr >= hi: return True
    return fr >= hi
def grid_cover(xr, wr, Dfun, NX, NW):
    fails = 0
    for i in range(NX):
        x0 = xr[0] + (xr[1] - xr[0]) * i / NX; x1 = xr[0] + (xr[1] - xr[0]) * (i + 1) / NX
        for jw in range(NW):
            w0 = wr[0] + (wr[1] - wr[0]) * jw / NW; w1 = wr[0] + (wr[1] - wr[0]) * (jw + 1) / NW
            lo, hi = Dfun(x0, x1)
            if not covers(robust(x0, x1, w0, w1), lo, hi): fails += 1
    return fails
tail = 0
for p in (5, 6):
    for wr in ((F(0), F(5, 24)), (F(19, 24), F(1))):
        tail += grid_cover((p - F(1, 24), p + F(1, 24)), wr, lambda a, b: (F(23, 24), F(49, 24)), 16, 16)
print("B1. tail (gamma <= 1/24), 4 x 256 uniform rectangles: uncovered", tail)
g = {1: F(1, 4), 2: F(1, 6), 3: F(1, 12), 4: F(1, 18)}
gate = 0; cells = 0
for p in (5, 6):
    Dfun = (lambda a, b: (6 - b, 7 - a)) if p == 5 else (lambda a, b: (a - 5, b - 4))
    for k in (1, 2, 3, 4):
        for side in ("slow", "fast"):
            a, b = (p - g[k], F(p)) if side == "slow" else (F(p), p + g[k]); sh = 1 if side == "slow" else 0
            N = 64
            for i in range(N):
                x0 = a + (b - a) * i / N; x1 = a + (b - a) * (i + 1) / N
                w0, w1 = sh + k * (x0 - p), sh + k * (x1 - p)   # w is affine in X: exact on the piece
                S = []
                for u in U:   # phase w + (X-j)u = sh + k(X-p) + (X-j)u, affine in X: test both ends
                    ok = True
                    for j in (1, 2, 3):
                        vals = [sh + k * (x - p) + (x - j) * u for x in (x0, x1)]
                        m = floor(min(vals))
                        if not (min(vals) >= m + R and max(vals) <= m + 1 - R): ok = False; break
                    if ok: S.append(u)
                cells += 1
                lo, hi = Dfun(x0, x1)
                if not covers(S, lo, hi): gate += 1
print("B2. 16 gate cells x 64 uniform X-pieces =", cells, "pieces: uncovered", gate)
# window arithmetic used in both notes
for k in (1, 2, 3, 4): pass
print("window: [k, k+5/3] inside [1/(6g), 5/(6g)] for k = ceil(1/(6g)) iff 1/(6g) + 1 + 5/3 <= 5/(6g) iff g <= 1/4:",
      all((1 / (6 * gg) + 1 + F(5, 3) <= 5 / (6 * gg)) == (gg <= F(1, 4)) for gg in [F(i, 96) for i in range(1, 49)]))
