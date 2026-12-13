"""Rule 10 for the 11 common-piece exceptions (order6_triple_piece_probe_v1.out).
For b large and c = b + p, d = b + D (p = c - b, D = d - b), near a time R the phase of reading q is
bR + (q - b)R; over one turn of bR (length 6/b in R) the slow offsets 0, pR, DR (mod 6) barely move, and
{b, c, d} are all clear exactly when bR places the three offsets inside a clear band of length 4.  So the longest
common piece is about (4 - s(R))/b, where s(R) is the shortest circular arc (mod 6) holding 0, pR, DR.
Prediction: longest piece x d ~ 4 - min over R in [1, 5] of s(R).  Exact comparison on the 11 inputs, then the
map of (p, D) where min s > 2 (no piece of length 2/d for large b)."""
from fractions import Fraction as F
from order6_clearset_v1 import clear_set
def spread(pts):
    xs = sorted(x % 6 for x in pts)
    gaps = [xs[i + 1] - xs[i] for i in range(len(xs) - 1)] + [xs[0] + 6 - xs[-1]]
    return 6 - max(gaps)
def min_spread(p, D, M=4000):
    best = (10, None)
    for i in range(M + 1):
        R = 1 + 4 * F(i, M)
        s = spread([0, p * R, D * R])
        if s < best[0]: best = (s, R)
    return best
ex = [((53, 74), (63, 52), (70186, 883)), ((17, 23), (94, 81), (43075, 472)), ((26, 35), (118, 87), (93385, 984)),
      ((75, 98), (118, 87), (38523, 689)), ((77, 100), (27, 22), (44421, 566)), ((46, 59), (117, 95), (77159, 908)),
      ((83, 98), (8, 7), (42206, 717)), ((63, 61), (90, 97), (69217, 944)), ((21, 17), (47, 73), (43713, 847)),
      ((75, 98), (118, 87), (132622, 593)), ((83, 98), (8, 7), (74405, 316))]
print("p = c-b, D = d-b, b; longest piece x d (exact clear set); 4 - min s(R) (slow-offset prediction); argmin R")
for (pc, dd, bb) in ex:
    p = F(*pc); D = p + F(*dd); b = F(*bb); c = b + p; d = b + D
    cs = clear_set(6, [F(1), b, c, d], F(1), F(5)); L = max(y - x for x, y in cs)
    s, R = min_spread(p, D)
    print("  p=%.3f D=%.3f b=%.1f   piece*d=%.4f   4-min s=%.4f   at R=%.3f" % (p, D, b, float(L * d), float(4 - s), float(R)))
# map: for p in (0, 8], D in [p, 8+p] grid, where is min s > 2 ?
print("\nGrid p, D in steps of 1/20 over p in (0, 8], D - p in [0, 8]: points with min_R s(R) > 2")
bad = []
for i in range(1, 161):
    for j in range(0, 161):
        p = F(i, 20); D = p + F(j, 20)
        s, R = min_spread(p, D, 400)
        if s > 2: bad.append((p, D, s, R))
print("  count %d of %d" % (len(bad), 160 * 161))
for p, D, s, R in bad[:60]:
    print("  p=%s D=%s min s=%.3f at R=%.3f" % (p, D, float(s), float(R)))
# Where is the spread small?  s(1), s(5), and the minimum over the interior [1 + 1/20, 5 - 1/20]
print("\nSpread at the window edges and inside, for the 11 inputs and the AP offsets p = 1, D = 2")
def interior_min(p, D, M=4000):
    return min(spread([0, p * R, D * R]) for R in (F(21, 20) + F(39, 10) * F(i, M) for i in range(M + 1)))
for (pc, dd, bb) in ex + [((1, 1), (1, 1), (100, 1))]:
    p = F(*pc); D = p + F(*dd)
    print("  p=%.3f D=%.3f  s(1)=%.3f  s(5)=%.3f  min inside=%.3f" % (p, D, float(spread([0, p, D])), float(spread([0, 5 * p, 5 * D])), float(interior_min(p, D))))
