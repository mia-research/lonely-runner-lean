"""E1098: at the points where two_time_order8_v1 (grid i/48) failed, compute the EXACT core-clear set in [0, 2]
and test the continuous criterion: y * (clear set) mod 1 is not inside an open arc of length 1/4 (then for every
third phase wy some clear time also clears y at 1/8).  401 y values per point.  Exact Fractions."""
from fractions import Fraction as F
from math import floor
R = F(1, 8)
def clear_set(w, c, k0, T=F(2)):
    bps = {F(0), T}
    for k in range(k0, k0 + 5):
        r = k + c
        for m in range(-1, int(r * T) + 3):
            for e in (R, 1 - R):
                t = (m + e - w) / r
                if 0 <= t <= T: bps.add(t)
    b = sorted(bps)
    ok = lambda t: all(R <= (w + (k + c) * t) - floor(w + (k + c) * t) <= 1 - R for k in range(k0, k0 + 5))
    return [(p, q) for p, q in zip(b, b[1:]) if ok((p + q) / 2)]
def not_in_quarter_arc(S, y):
    pts = []
    for p, q in S:
        a, b = y * p, y * q
        if b - a >= 1: return True
        a0 = a - floor(a); b0 = a0 + (b - a)
        pts += [(a0, b0)] if b0 <= 1 else [(a0, F(1)), (F(0), b0 - 1)]
    pts.sort(); mg = []
    for a, b in pts:
        if mg and a <= mg[-1][1]: mg[-1] = (mg[-1][0], max(mg[-1][1], b))
        else: mg.append((a, b))
    gaps = [mg[i + 1][0] - mg[i][1] for i in range(len(mg) - 1)] + [1 - mg[-1][1] + mg[0][0]]
    return max(gaps) < F(3, 4)
for name, w, c, k0, yr in [("L1P", F(43, 96), F(0), 3, (F(3, 4), F(2))), ("L1P", F(53, 96), F(0), 3, (F(3, 4), F(2))),
                           ("L0P", F(23, 96), F(0), 2, (F(1), F(9, 4))), ("L0P", F(33, 96), F(0), 2, (F(1), F(9, 4)))]:
    S = clear_set(w, c, k0)
    widths = [q - p for p, q in S]
    bad = sum(1 for i in range(401) if not not_in_quarter_arc(S, yr[0] + (yr[1] - yr[0]) * i / 400))
    print(name, "w =", w, "c =", c, "| clear intervals:", len(S), "min width %.4f max width %.4f" % (float(min(widths)), float(max(widths))), "| y failing:", bad, "/ 401")
# Point-level two-time test at the same points (w, c fixed, so robustness is exact), grids i/48 and i/240.
exec(open("two_time_order8_v1.py").read().split("stats = {}")[0].replace("U = [F(i, 48) for i in range(97)]", "U = []"))
for name, w, c, k0, yr in [("L1P", F(43, 96), F(0), 3, (F(3, 4), F(2))), ("L1P", F(53, 96), F(0), 3, (F(3, 4), F(2))),
                           ("L0P", F(23, 96), F(0), 2, (F(1), F(9, 4))), ("L0P", F(33, 96), F(0), 2, (F(1), F(9, 4)))]:
    res = []
    for N in (48, 240):
        U[:] = [F(i, N) for i in range(2 * N + 1)]
        S = robust(k0, w, w, c, c)
        res.append("grid i/%d: %d clear grid times, two-time cover %s" % (N, len(S), covers(S, *yr)))
    print(name, "w =", w, "|", " ; ".join(res))
