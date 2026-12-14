"""E1099 exception study: the v3 residual at (w, c) = (3/8, 0), ghost 6 (core readings k = 2..5).
1. Exact core-clear set S in [0, 2].
2. Exact search for a blocking: y1, y2 on a rational grid in R1 x R2, wy1, wy2 on a grid; S is blocked iff
   every closed interval of S lies inside the union of the two open blocked sets
   B_i = {t : circDist(wy_i + y_i t) < 1/8}.  Containment is decided exactly (interval arithmetic in Fractions)."""
from fractions import Fraction as F
from math import floor, ceil
R = F(1, 8)
def clear_set(w, c, k0, T=F(2)):
    bps = {F(0), T}
    for k in range(k0, k0 + 4):
        r = k + c
        for m in range(-1, int(r * T) + 3):
            for e in (R, 1 - R):
                t = (m + e - w) / r
                if 0 <= t <= T: bps.add(t)
    b = sorted(bps)
    ok = lambda t: all(R <= (w + (k + c) * t) - floor(w + (k + c) * t) <= 1 - R for k in range(k0, k0 + 4))
    iv = [(p, q) for p, q in zip(b, b[1:]) if ok((p + q) / 2)]
    pts = [p for p in b if ok(p) and not any(a <= p <= q for a, q in iv)]
    return iv, pts
def blocked_intervals(y, wy, T=F(2)):
    # open intervals of t in [0, T] with wy + y t in (n - 1/8, n + 1/8)
    out = []
    for n in range(floor(wy) - 1, ceil(wy + y * T) + 2):
        a, b = (n - R - wy) / y, (n + R - wy) / y
        if b > 0 and a < T: out.append((a, b))
    return out
def covered(iv, pts, B):
    # every point of each closed interval / isolated point lies in the union of open intervals B
    B = sorted(B)
    def cov_point(x): return any(a < x < b for a, b in B)
    for p, q in iv:
        x = p
        while True:
            nxt = [b for a, b in B if a < x < b]
            if not nxt: return False
            x = max(nxt)
            if x > q: break
    return all(cov_point(x) for x in pts)
for w in (F(3, 8), F(5, 8)):
    iv, pts = clear_set(w, F(0), 2)
    print("w =", w, "c = 0: clear set intervals", [(str(p), str(q)) for p, q in iv], "isolated", [str(x) for x in pts])
    found = []
    for R1, R2 in [((F(1), F(9, 4)), (F(2), F(13, 4))), ((F(3, 4), F(2)), (F(7, 4), F(3)))]:
        for i in range(0, 21):
            y1 = R1[0] + (R1[1] - R1[0]) * i / 20
            for j in range(0, 21):
                y2 = R2[0] + (R2[1] - R2[0]) * j / 20
                for a in range(48):
                    B1 = blocked_intervals(y1, F(a, 48))
                    for b in range(48):
                        if covered(iv, pts, B1 + blocked_intervals(y2, F(b, 48))):
                            found.append((str(y1), str(y2), str(F(a, 48)), str(F(b, 48))))
    print("   exact blockings found on the grid:", len(found), found[:6])
