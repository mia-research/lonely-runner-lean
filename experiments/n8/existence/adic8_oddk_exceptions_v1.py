"""The 7-subsets of [1,30] with no lonely instant k/8^a at ODD k for a <= a0 + 3 (adic8_classes_v1_N30.out),
and the one needing a0 + 2.  For each: classes, every lonely instant k/8^a (a <= 4, any k) in lowest terms, and
the lonely set within one period by an exact scan of the candidate instants j/(8 d) +- (the band edges)."""
import itertools, math
from fractions import Fraction as F
exec(open("adic8_classes_v1.py").read().split("greedy_pass = ")[0].replace("N = int(sys.argv[1]) if len(sys.argv) > 1 else 30", "N = 30"))
def lonely_any(S, a):
    P = 8 ** a
    return [F(k, P) for k in range(1, P) if all(8 ** (a - 1) <= d * k % P <= 7 * 8 ** (a - 1) for d in S)]
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
out = []
for S in itertools.combinations(range(1, 31), 7):
    wmax = max(info[d][0] for d in S); a0 = wmax + 1
    ok = [a for a in range(a0, a0 + 4) if lonely_at(S, a)]
    if not ok or ok[0] >= a0 + 2: out.append((S, a0, ok[:1]))
for S, a0, ok in out:
    print("set", S, " classes (d: w, m, type):", [(d, info[d]) for d in S], " a0 =", a0, " first odd-k level:", ok)
    allk = sorted({t for a in range(1, 5) for t in lonely_any(S, a)})
    print("    lonely k/8^a (any k, a <= 4), lowest terms:", [str(t) for t in allk[:12]], "... total", len(allk))
    # all lonely instants in (0,1): edges of bands are (j +- 1/8)/d; check each edge and report the lonely ones
    edges = sorted({F(8 * j + s, 8 * d) for d in S for j in range(d + 1) for s in (1, -1) if 0 < F(8 * j + s, 8 * d) < 1})
    lon = [t for t in edges if all(dist(d * t) >= F(1, 8) for d in S)]
    print("    lonely band edges in (0,1):", [str(t) for t in lon])
