"""Exact replays (Fraction) of the six-runner examples in the colleague notes of 2026-12-13, with the
cascade of lap_chamber_lp_v1.trace (start R = 1, largest exit, first lonely instant). For each subject the
readings are |v_j - v_s| divided by that subject's own d_min; x = R/6 is the normalised first time.
Notes: "Why the cascade knows" (AP + fast runner), "Doubled GRID slots" (1,2,3,5,9,34),
"Two doubled AP blocks" (1,2,3,7,8,9), "Three tight readings" (readings 1,5,7,11,13),
"The endpoint cone" (readings 1, 12/5, 33/10, 43/10, 6)."""
from fractions import Fraction as F
from lap_chamber_lp_v1 import trace
def first(speeds, s, n=6):
    rd = sorted(abs(F(v) - F(s)) for v in speeds if F(v) != F(s)); d = rd[0]
    R, w, _ = trace([x / d for x in rd], n); return R / n, len(w), d
cases = [("AP plus fast runner", [1, 2, 3, 4, 5, F(61, 10)], [1], {1: F(125, 153)}),
         ("doubled slot", [1, 2, 3, 5, 9, 34], [1, 2, 3, 5, 9, 34],
          {1: F(1, 6), 2: F(1, 6), 3: F(37, 186), 5: F(1, 6), 9: F(14, 75), 34: F(1, 6)}),
         ("two doubled AP blocks", [1, 2, 3, 7, 8, 9], [1, 2, 3, 7, 8, 9],
          {1: F(7, 36), 2: F(7, 30), 3: F(7, 24), 7: F(7, 24), 8: F(7, 30), 9: F(7, 36)}),
         ("three tight readings", [1, 2, 6, 8, 12, 14], [1], {1: F(1, 6)}),
         ("endpoint cone", [1, 2, F(17, 5), F(43, 10), F(53, 10), 7], [1], {1: F(19, 36)})]
bad = 0
for name, V, subs, claim in cases:
    for s in subs:
        x, mv, d = first(V, s); ok = (x == claim[s]); bad += (not ok)
        print("%-22s subject %-6s d_min %-5s first x = %-8s moves %2d  note %-8s %s" % (name, s, d, x, mv, claim[s], "agree" if ok else "DIFFER"))
print("disagreements:", bad)
