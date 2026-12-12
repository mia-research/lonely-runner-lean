"""Order 5 near the AP: the predicted word of an end subject against the cascade, all 81 patterns of
order5_near_ap_v1.py (gaps 1 + e/1000, e in {-1,0,1}), both ends. Gaps read outward from the
subject: g1 nearest, then g2, g3, g4. Rule (derived from the in-the-way tests, ORDER5 note §5):
  displaced iff g2 + g3 + g4 > 3 g1 (span > 4 g1); then word 'dcb' iff g1 + g2 > 2 g3, else 'dc';
  landing t = 6/(5 (g1+g2+g3)) for 'dc' and t = 6/(5 (g1+g2)) for 'dcb'.
Exact Fractions."""
import itertools
from fractions import Fraction as F
from order5_word_map_v1 import cascade

E = F(1, 1000)
n = bad = 0
for es in itertools.product((-1, 0, 1), repeat=4):
    gaps = [1 + e * E for e in es]
    for side, gs in (("left", gaps), ("right", gaps[::-1])):
        g1, g2, g3, g4 = gs
        b, c, d = (g1 + g2) / g1, (g1 + g2 + g3) / g1, (g1 + g2 + g3 + g4) / g1
        R, word = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
        w = "".join(x for x, k in word) or "-"
        t = R / (5 * g1)
        if g2 + g3 + g4 > 3 * g1:
            pw, pt = ("dcb", F(6) / (5 * (g1 + g2))) if g1 + g2 > 2 * g3 else ("dc", F(6) / (5 * (g1 + g2 + g3)))
        else:
            pw, pt = "-", F(1) / (5 * g1)
        n += 1
        if (w, t) != (pw, pt):
            bad += 1
            print("MISMATCH", es, side, w, t, pw, pt)
print(f"end cases: {n}; rule mismatches: {bad}")
