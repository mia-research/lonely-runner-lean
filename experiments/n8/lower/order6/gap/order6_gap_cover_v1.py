"""Order six, gap region: exact box search for the two gap lemmas (design in ORDER6_PLAN_v4 §4).
FAR (b, c, d pieces in every lap of a window): box [p0,p1]x[D0,D1] needs S, phi in [1, 5 - lam], m, m' with
   6m + 1 - phi <= p0 S,  p1 (S + W + 6/B) <= 6m + 5 - lam - phi   (same for D with m'),
   1 <= S,  S + 6/B + W + lam/B <= 5.
 Then e is clear somewhere unless |e - k b| < Emax = (2 - lam)/(W - 6/B), k = nearest integer to e/b.
NEAR (e = k b + E', |E'| < Emax, k = 1..5; k = 1 needs E' >= D): box in (p, D, E') needs S, phi in [1, 5],
   m, m', m'' with the c, d conditions on [S, S + 6/B] with band [1, 5] and
   6m'' + 1 - k phi <= min(E0 S, E0 (S + 6/B)),  max(E1 S, E1 (S + 6/B)) <= 6m'' + 5 - k phi.
Usage: B lam W pmin pmax Dmin Dmax MS"""
import sys, math
from fractions import Fraction as F
def setup(Bv, lv, Wv):
    global B, lam, W, Emax
    B, lam, W = F(Bv), F(lv), F(Wv); Emax = (2 - lam) / (W - 6 / B)

RG = [F(1) + F(i, 80) for i in range(0, 320)]
def phis(lo, hi, top, plo=F(1), phi_hi=None):
    """phi in [1, phi_hi] with 6m+1-phi <= lo and hi <= 6m+top-phi: interval list with m."""
    out = []
    for m in range(math.floor((lo - 6) / 6) - 1, math.ceil((hi + 6) / 6) + 2):
        a = max(plo, 6 * m + 1 - lo); z = min(phi_hi, 6 * m + top - hi)
        if a <= z: out.append((a, z, m))
    return out
def inter(A, Bl):
    return [(max(a, c), min(z, w), (m, n) if not isinstance(m, tuple) else m + (n,)) for a, z, m in A for c, w, n in Bl if max(a, c) <= min(z, w)]
def far_ok(p0, p1, d0, d1):
    for S in RG:
        if S + 6 / B + W + lam / B > 5: break
        top = 5 - lam; hiR = S + W + 6 / B
        I = inter(phis(p0 * S, p1 * hiR, top, phi_hi=5 - lam), phis(d0 * S, d1 * hiR, top, phi_hi=5 - lam))
        if I: a, z, mm = I[0]; return (S, (a + z) / 2, mm)
    return None
def near_ok(k, p0, p1, d0, d1, e0, e1):
    for S in RG:
        if S + 6 / B > 5: break
        hiR = S + 6 / B
        I = inter(phis(p0 * S, p1 * hiR, 5, phi_hi=F(5)), phis(d0 * S, d1 * hiR, 5, phi_hi=F(5)))
        if not I: continue
        lo, hi = min(e0 * S, e0 * hiR), max(e1 * S, e1 * hiR)
        for a, z, mm in I:
            # e: 6m''+1 <= k phi + lo,  k phi + hi <= 6m''+5  ->  phi in [(6m''+1-lo)/k, (6m''+5-hi)/k]
            for m3 in range(math.floor((k * a + lo - 6) / 6) - 1, math.ceil((k * z + hi + 6) / 6) + 2):
                x = max(a, (6 * m3 + 1 - lo) / k); y = min(z, (6 * m3 + 5 - hi) / k)
                if x <= y: return (S, (x + y) / 2, mm + (m3,))
    return None
def cover2(f, box, depth_cap):
    cells, bad = [], []
    def rec(b):
        p0, p1, d0, d1 = b
        if p0 > d1: return
        w = f(*b)
        if w: cells.append((b, w)); return
        if p1 - p0 <= depth_cap and d1 - d0 <= depth_cap: bad.append(b); return
        if d1 - d0 >= p1 - p0: m = (d0 + d1) / 2; rec((p0, p1, d0, m)); rec((p0, p1, m, d1))
        else: m = (p0 + p1) / 2; rec((p0, m, d0, d1)); rec((m, p1, d0, d1))
    rec(box); return cells, bad
if __name__ == "__main__":
    setup(sys.argv[1], sys.argv[2], sys.argv[3])
    P0, P1, D0g, D1g, MS = F(sys.argv[4]), F(sys.argv[5]), F(sys.argv[6]), F(sys.argv[7]), int(sys.argv[8])
    cells, bad = cover2(far_ok, (P0, P1, D0g, D1g), F(1, MS))
    print("B=%s lam=%s W=%s Emax=%s (%.4f)" % (B, lam, W, Emax, float(Emax)))
    print("FAR on p [%s,%s] x D [%s,%s]: %d cells, %d unresolved (side <= 1/%d)" % (P0, P1, D0g, D1g, len(cells), len(bad), MS))
    # NEAR: for each k, cover (p, D, E') boxes
    tot_bad = 0
    for k in range(1, 6):
        Elo = -Emax if k > 1 else D0g
        if k == 1 and Elo >= Emax: print("k=1: E' >= D > Emax, empty"); continue
        ncells, nbad = [], []
        def rec3(b):
            p0, p1, d0, d1, e0, e1 = b
            if p0 > d1: return
            w = near_ok(k, *b)
            if w: ncells.append((b, w)); return
            if max(p1 - p0, d1 - d0, e1 - e0) <= F(1, MS): nbad.append(b); return
            widths = [p1 - p0, d1 - d0, e1 - e0]; i = widths.index(max(widths))
            lo, hi = b[2 * i], b[2 * i + 1]; m = (lo + hi) / 2
            b1 = list(b); b2 = list(b); b1[2 * i + 1] = m; b2[2 * i] = m
            rec3(tuple(b1)); rec3(tuple(b2))
        rec3((P0, P1, D0g, D1g, Elo, Emax))
        tot_bad += len(nbad)
        print("NEAR k=%d, E' in [%.4f, %.4f]: %d cells, %d unresolved" % (k, float(Elo), float(Emax), len(ncells), len(nbad)))
        for b in nbad[:6]: print("   ", [float(x) for x in b])
