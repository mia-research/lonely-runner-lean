"""Lead's independent check of RETURN_REPORT_v1 witnesses A and B (E1061). Order five, readings in units of the slowest,
R = 5t; reading x clear at R iff R x mod 5 in [1, 4]. Cascade from R = 1 to the largest exit (5K+1)/x among readings in the
way; first lonely R by exact interval intersection of clear sets on (0, 10]. Exact Fractions."""
from fractions import Fraction as F
from math import floor
def inway(x, R):
    y = (R * x) % 5
    return y < 1 or y > 4
def cascade(xs):
    R = F(1); trace = [(R, None)]
    while True:
        ex = [((5 * floor(R * x / 5 + F(1, 2)) + 1) / x, x) for x in xs if inway(x, R)]
        if not ex: return trace
        R, who = max(ex); trace.append((R, who))
def first_lonely(xs, H=10):
    S = [(F(0), F(H))]
    for x in xs:
        cl = [(F(5 * j + 1) / x, F(5 * j + 4) / x) for j in range(0, int(H * x / 5) + 2)]
        S = [(max(a, c), min(b, d)) for a, b in S for c, d in cl if max(a, c) <= min(b, d)]
    return min(a for a, b in S if a > 0)
for name, xs in [("A", (F(1), F(113, 50), F(337, 100), F(91, 10))), ("B", (F(1), F(227, 100), F(341, 100), F(181, 20)))]:
    tr = cascade(xs); lab = {xs[1]: "b", xs[2]: "c", xs[3]: "d"}
    print(name, [str(x) for x in xs], "trace:", [(str(R), lab.get(w, "-")) for R, w in tr])
    print("   landing", tr[-1][0], "first lonely", first_lonely(xs), "landing > 27/8:", tr[-1][0] > F(27, 8))
