"""E1074 Rule 10: the two words certifying sup 95/11 (E1073's 12-move word, E1074's 14-move word).
Prints word length, exact landing, certified sup, and the nonzero certificate multipliers with their rows."""
from fractions import Fraction as F
from lap_chamber_lp_v1 import certify, trace, chamber_rows
for name, r in [("E1073", [F(1), F('2.38829'), F('2.89478'), F('3.79955'), F('5.00003')]),
                ("E1074", [F(1), F(1894, 781), F(947, 323), F(12311, 3197), F(1894, 375)])]:
    R, w, _ = trace(r, 6); c = certify(r, 6)
    print(name, "moves", len(w), "landing", R, "sup", c[1], "first value", c[0])
    try:
        rows = chamber_rows(r, 6)[2]
        for i, y in enumerate(c[2]):
            if y != 0: print("  row", i, "multiplier", y, "coefficients on (1, b, c, d, e):", [str(a) for a in rows[i]], "(row . x <= 0)")
    except Exception as ex:
        print("  rows unavailable:", ex, [(i, y) for i, y in enumerate(c[2]) if y != 0])
