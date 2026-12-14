"""E1101: why the four-coordinate cover needs a plane cut at the AP corner (subject 7, speed 8 + d3).  Exact.
At d = 0 the readings of subject 7 are 7, 6, ..., 1 and the lonely times in (0, 1) are u/8, u odd (all phases are
multiples of 1/8, so two readings sit on band edges).  For each u: the two tight readings, and for the time
anchored at one of them, the exact condition the other needs on the corner.  u = 1 and u = 7 give 7 d2 <= 6 d3 and
7 d2 >= 6 d3; u = 3 and u = 5 give 5 d0 <= 2 d3 and 5 d0 >= 2 d3.  Each pair covers the corner along a plane through
the corner, so no box around the corner lies on one side of it.
Then: which cut leaves of box4_cover_v2 for subject 7 touch the corner, and their planes."""
from fractions import Fraction as F
from box4_cover_v2 import rd, build, D, n
k = 7
for u in (1, 3, 5, 7):
    t0 = F(u, 8); ph = {o: (rd(k, o)[0] * t0) % 1 for o in range(n) if o != k}
    tight = [o for o in ph if ph[o] in (F(1, 8), F(7, 8))]
    lo = [o for o in tight if ph[o] == F(1, 8)][0]; hi = [o for o in tight if ph[o] == F(7, 8)][0]
    a, b = rd(k, lo), rd(k, hi); ya, yb = a[0] * t0, b[0] * t0
    # anchored at reading lo: t = ya / r_lo(d); need r_hi(d) * t <= yb, i.e. ya r_hi(d) <= yb r_lo(d)  (affine in d)
    f = (yb * a[0] - ya * b[0], tuple(yb * x - ya * y for x, y in zip(a[1], b[1])))
    print(f"t0 = {u}/8: tight readings {lo} (phase 1/8, r = {a[0]} + {[str(x) for x in a[1]]}) and {hi} (phase 7/8, r = {b[0]} + {[str(x) for x in b[1]]});"
          f" anchored at {lo}, the other stays in band iff {str(f[0])} + {[str(x) for x in f[1]]} . d >= 0")
tr = build(k, [(F(0), F(1))] * D, 0)
def walk(nd):
    if nd[0] == 'split':
        for ch in nd[3]: yield from walk(ch)
    else: yield nd
for nd in walk(tr):
    if all(lo == 0 for lo, hi in nd[1]):
        print("corner leaf:", nd[0], "box", [(str(lo), str(hi)) for lo, hi in nd[1]],
              ("plane " + str(nd[2][0]) + " + " + str([str(x) for x in nd[2][1]]) + " . d = 0") if nd[0] == 'cut' else "",
              ("times " + str(nd[3][1]) + " / " + str(nd[4][1])) if nd[0] == 'cut' else "")
