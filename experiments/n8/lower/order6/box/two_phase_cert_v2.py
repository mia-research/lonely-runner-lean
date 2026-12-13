"""Two-phase per-lap lemma, exact certificate (E1096).
State: core phase w and third phase wy in [0, 1], drift c, third speed y (boxes below).
Readings at tau: core w + (k + c) tau, k in K (five consecutive integers); third wy + y tau.
Claim (v2: T1 = 2, the bound the pair window needs for gap <= 1/4): some tau in [0, T1] makes all of them clear at 1/8.
Witness: reading i at a band edge, tau = (j + s - w_i)/r_i, s in {1/8, 7/8}.  Every constraint
  (m + 1/8) r_i <= w_o r_i + r_o (j + s - w_i) <= (m + 7/8) r_i,   0 <= j + s - w_i <= T1 r_i,   r_i > 0
is multilinear in (w, wy, c, y) (no variable squared), so it holds on a box iff it holds at the 16 vertices."""
from fractions import Fraction as F
from math import floor
from itertools import product
import sys
R = F(1, 8); T1 = F(2); MAXD = 9

def run(name, K, cr, yr):
    K = list(K)
    def readings(x):   # x = (w, wy, c, y): list of (rate, phase)
        w, wy, c, y = x
        return [(k + c, w) for k in K] + [(y, wy)]
    def clear(f):
        f = f - floor(f); return R <= f <= 1 - R
    def try_w(box, wit):
        i, j, s = wit
        x0 = tuple((lo + hi) / 2 for lo, hi in box); rd = readings(x0)
        ri, wi = rd[i]
        num = j + s - wi
        if ri <= 0 or num < 0 or num > T1 * ri: return False
        tau = num / ri; ms = {}
        for o, (ro, wo) in enumerate(rd):
            if o == i: continue
            ph = wo + ro * tau
            if not clear(ph): return False
            ms[o] = floor(ph)
        for x in product(*box):
            rd = readings(x); ri, wi = rd[i]; num = j + s - wi
            if ri <= 0 or num < 0 or num > T1 * ri: return False
            for o, m in ms.items():
                ro, wo = rd[o]; val = wo * ri + ro * num
                if not ((m + R) * ri <= val <= (m + 1 - R) * ri): return False
        return True
    def cands(box):
        x0 = tuple(float((lo + hi) / 2) for lo, hi in box)
        rd = [(float(a), float(b)) for a, b in readings(x0)]; out = []
        for i, (ri, wi) in enumerate(rd):
            for j in range(-1, 6):
                for s in (float(R), float(1 - R)):
                    tau = (j + s - wi) / ri
                    if tau < -1e-12 or tau > float(T1) + 1e-12: continue
                    mg = min(min((wo + ro * tau) % 1, 1 - (wo + ro * tau) % 1) for o, (ro, wo) in enumerate(rd) if o != i)
                    if mg >= float(R) - 1e-12: out.append((mg, (i, j, F(s).limit_denominator(8))))
        out.sort(key=lambda z: -z[0]); return [z[1] for z in out]
    fails = []; n_ok = [0]; maxdepth = [0]
    def cover(box, depth):
        for wit in cands(box)[:30]:
            if try_w(box, wit): n_ok[0] += 1; maxdepth[0] = max(maxdepth[0], depth); return
        if depth >= MAXD: fails.append(box); return
        mids = [(lo + hi) / 2 for lo, hi in box]
        for ch in product(*[((lo, m), (m, hi)) for (lo, hi), m in zip(box, mids)]):
            cover(list(ch), depth + 1)
    # split w and wy only at first (c, y ranges stay whole until needed)
    cover([(F(0), F(1)), (F(0), F(1)), cr, yr], 0)
    print(f"{name}: K = {K[0]}..{K[-1]}, c in [{cr[0]}, {cr[1]}], y in [{yr[0]}, {yr[1]}]: {n_ok[0]} boxes certified (max depth {maxdepth[0]}), uncertified {len(fails)}")
    if fails:
        print("   uncertified e.g.", [[tuple(map(str, b)) for b in f] for f in fails[:3]])
    sys.stdout.flush()

Q = F(1, 4)
run("line0 P", range(2, 7), (-Q, F(0)), (F(1), F(9, 4)))
run("line0 Q", range(2, 7), (F(0), Q), (F(3, 4), F(2)))
run("line1 P", range(3, 8), (-Q, F(0)), (F(3, 4), F(2)))
run("line1 Q", range(3, 8), (F(0), Q), (F(1), F(9, 4)))
