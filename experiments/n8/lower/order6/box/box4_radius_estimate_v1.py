"""E1101 design estimate (FLOAT, indicative only, not a certificate): best L-inf radius of an anchored time at random
points of the four-coordinate box, outside the near-pair region; estimated cubes = mean 1/(2r)^4.  Used only to see
that the v1 cover (box4_cover_v1) was far above what the times allow; v2 was then written.  Usage: SUBJECT N"""
# times; estimated cube count = mean over x of 1/(2r)^4 (volume 1).  Points within the near-pair region skipped.
import random, sys
from math import floor
sys.path.insert(0, ".")
from box4_cover_v2 import rd, n, D, pairs
k = int(sys.argv[1]); N = int(sys.argv[2]); random.seed(1)
R = 0.125
def f(a): return (float(a[0]), [float(c) for c in a[1]])
RD = {o: f(rd(k, o)) for o in range(n) if o != k}
def ev(a, x): return a[0] + sum(c * xi for c, xi in zip(a[1], x))
def best(x):
    rc = {o: ev(RD[o], x) for o in RD}; b = 0
    for oi, ri in rc.items():
        if ri <= 1e-9: continue
        for j in range(0, int(16 * ri) + 1):
            for s in (R, 1 - R):
                q = j + s; t = q / ri; rad = 1e9
                for o in rc:
                    if o == oi: continue
                    y = rc[o] * t; m = floor(y)
                    for (cr, cq) in ((1, -(m + R)), (-1, m + 1 - R)):
                        # form: cr*q*r_o + cq*r_i >= 0
                        val = cr * q * rc[o] + cq * ri
                        g = sum(abs(cr * q * a + cq * b) for a, b in zip(RD[o][1], RD[oi][1]))
                        rad = min(rad, val / g if g > 0 else (1e9 if val >= 0 else -1))
                if rad > b: b = rad
    return b
tot = 0; cnt = 0; hist = {}
for _ in range(N):
    x = [random.random() for _ in range(D)]
    if any(k in (p, q) and ev(f(rd(p, q)), x) <= 0.25 for p, q in pairs): continue
    r = best(x); cnt += 1
    r = max(r, 1e-6); tot += 1 / (2 * min(r, 0.5)) ** 4
    b = floor(-__import__("math").log2(min(r, 0.5) * 2)); hist[b] = hist.get(b, 0) + 1
print("subject", k, "points", cnt, "estimated cubes (fraction of box outside near region)", round(tot / N), "radius log2 histogram", sorted(hist.items()))
