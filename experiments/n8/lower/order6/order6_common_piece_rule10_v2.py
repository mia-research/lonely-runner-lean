"""Rule 10, v2: the 11 exceptions (order6_triple_piece_probe_v1) and the 24 (order6_piece_ratio_probe_v1), exact.
For each input and each lap j of b meeting [1, 5]: the exact common clear piece of b, c, d inside that lap and
inside [1, 5], and the exact offset spread s_j = shortest arc (mod 6) holding 0, (c - b)R_j, (d - b)R_j at the lap's
first instant R_j = max((6j + 1)/b, 1).  Reports the lap with the longest piece, and the first lap (cut by R = 1).
Claim tested: no lap has spread below 2 at its start, the first lap is cut by the window edge, and the drift
(d - b) * 6/b per lap moves s across 2 between R = 1 and the first full lap."""
import random, math
from fractions import Fraction as F
def spread(pts):
    xs = sorted(x % 6 for x in pts)
    gaps = [xs[i + 1] - xs[i] for i in range(len(xs) - 1)] + [xs[0] + 6 - xs[-1]]
    return 6 - max(gaps)
def laps(b, c, d):
    out = []
    for j in range(math.floor((b - 5) / 6), math.ceil(5 * b / 6) + 1):
        lo = max(F(6 * j + 1) / b, F(6 * j + 1) / c * 0 + max((F(6 * k + 1) / c for k in [j_c(c, F(6 * j + 1) / b)]), default=0), F(1))
        out.append(j)
    return out
def common_piece_in_lap(b, c, d, j):
    lo, hi = max(F(6 * j + 1) / b, F(1)), min(F(6 * j + 5) / b, F(5))
    if lo >= hi: return None
    best = F(0)
    # c and d bands meeting [lo, hi]
    for q in (c, d):
        pass
    segs = [(lo, hi)]
    for q in (c, d):
        new = []
        for a, z in segs:
            for k in range(math.floor((q * a - 5) / 6), math.ceil((q * z - 1) / 6) + 1):
                x, y = max(a, F(6 * k + 1) / q), min(z, F(6 * k + 5) / q)
                if x <= y: new.append((x, y))
        segs = new
    return max((y - x for x, y in segs), default=F(0))
ex11 = [((53, 74), (63, 52), (70186, 883)), ((17, 23), (94, 81), (43075, 472)), ((26, 35), (118, 87), (93385, 984)),
        ((75, 98), (118, 87), (38523, 689)), ((77, 100), (27, 22), (44421, 566)), ((46, 59), (117, 95), (77159, 908)),
        ((83, 98), (8, 7), (42206, 717)), ((63, 61), (90, 97), (69217, 944)), ((21, 17), (47, 73), (43713, 847)),
        ((75, 98), (118, 87), (132622, 593)), ((83, 98), (8, 7), (74405, 316))]
inputs = [(F(*bb), F(*bb) + F(*pc), F(*bb) + F(*pc) + F(*dd), "E1067") for pc, dd, bb in ex11]
# regenerate the 24 of order6_piece_ratio_probe_v1 (same seeds and draws)
from order6_clearset_v1 import clear_set
for B, Rmax, N, seed in ((40, 2, 4000, 1), (200, 2, 3000, 2), (40, 1.1, 4000, 3), (1000, 1.02, 3000, 4)):
    random.seed(seed)
    for _ in range(N):
        b = F(math.exp(random.uniform(math.log(B), math.log(2 * B)))).limit_denominator(1000)
        c = b * F(random.uniform(1, Rmax)).limit_denominator(10**4); d = c * F(random.uniform(1, Rmax)).limit_denominator(10**4)
        if Rmax > 1.5: continue          # those two runs had no exceptions; skip the clear-set work
        cs = clear_set(6, [F(1), b, c, d], F(1), F(5)); L = max((y - x for x, y in cs), default=F(0))
        if L * d < 2: inputs.append((b, c, d, "ratio"))
print("%d inputs (11 from E1067, %d from the ratio probe)" % (len(inputs), len(inputs) - 11))
print("src    c-b    d-b      b   | first lap: cut?  piece*d  s_start | best lap: piece*d  s_start | min s_start over laps | drift/lap")
allok = True
for b, c, d, src in inputs:
    js = [j for j in range(math.floor((b - 5) / 6), math.ceil(5 * b / 6) + 1) if F(6 * j + 5) / b > 1 and F(6 * j + 1) / b < 5]
    rows = []
    for j in js:
        L = common_piece_in_lap(b, c, d, j)
        if L is None: continue
        Rj = max(F(6 * j + 1) / b, F(1))
        rows.append((j, L * d, spread([0, (c - b) * Rj, (d - b) * Rj]), F(6 * j + 1) / b < 1))
    first = rows[0]; best = max(rows, key=lambda r: r[1]); mins = min(r[2] for r in rows)
    print("%-6s %.3f  %.3f  %7.1f | %5s  %.4f  %.4f | %.4f  %.4f | %.4f | %.4f" % (src, float(c - b), float(d - b), float(b), first[3], float(first[1]), float(first[2]), float(best[1]), float(best[2]), float(mins), float((d - b) * 6 / b)))
    allok &= best[1] < 2
print("every input: longest common piece per lap below 2/d:", allok)
# For d - b = D < 2: the spread near R = 1 is D*R (< 2 only on [1, 2/D)); is that interval shorter than one lap 6/b?
print("\nPer lap: spread at the midpoint of the lap's longest common piece, against piece*d (exact)")
def pieces_in_lap(b, c, d, j):
    lo, hi = max(F(6 * j + 1) / b, F(1)), min(F(6 * j + 5) / b, F(5))
    if lo >= hi: return []
    segs = [(lo, hi)]
    for q in (c, d):
        new = []
        for a, z in segs:
            for k in range(math.floor((q * a - 5) / 6), math.ceil((q * z - 1) / 6) + 1):
                x, y = max(a, F(6 * k + 1) / q), min(z, F(6 * k + 5) / q)
                if x <= y: new.append((x, y))
        segs = new
    return segs
worst = F(0); n_start_low_later = 0; n_mid_low = 0; nl = 0
for b, c, d, src in inputs:
    js = [j for j in range(math.floor((b - 5) / 6), math.ceil(5 * b / 6) + 1) if F(6 * j + 5) / b > 1 and F(6 * j + 1) / b < 5]
    first = True
    for j in js:
        segs = pieces_in_lap(b, c, d, j)
        if not segs and F(6 * j + 5) / b <= 1: continue
        Rj = max(F(6 * j + 1) / b, F(1))
        s0 = spread([0, (c - b) * Rj, (d - b) * Rj])
        if s0 < 2 and not first: n_start_low_later += 1
        first = False
        if not segs: continue
        x, y = max(segs, key=lambda t: t[1] - t[0]); m = (x + y) / 2
        sm = spread([0, (c - b) * m, (d - b) * m]); nl += 1
        if sm < 2: n_mid_low += 1
        err = abs((y - x) * d - (4 - sm) * d / b * 0 - min(4 - sm, 4) * 1) if False else None
print("laps after the first with lap-start spread below 2:", n_start_low_later)
print("laps (%d with a common piece) whose spread at the piece midpoint is below 2: %d" % (nl, n_mid_low))

print("\nInputs with d - b < 2: length of [1, 2/D) against one lap 6/b of b")
cnt = 0; short = 0
for b, c, d, src in inputs:
    D = d - b
    if D < 2:
        cnt += 1; w = 2 / D - 1; ok = w < 6 / b; short += ok
        print("  %-6s D=%.4f b=%.1f  2/D-1=%.4f  6/b=%.4f  shorter: %s" % (src, float(D), float(b), float(w), float(6 / b), ok))
print("  %d of %d inputs with D < 2 have [1, 2/D) shorter than one lap" % (short, cnt))
