"""Instance of moved_grid_addon_lon (ArrangementGridN §12), order six, p = 5: subject speed 1, grid readings
1 + D, 2, 3, 4 (h = 1, q = 1, 2, 3, 4, nonzero mod 5), add-on reading 1/10 (r = 1/10, rho = 1/10).
M = max(1, ceil(2/(6 rho))) = 4; the budget D (5M + 1)/5 <= 1/5 - 1/6 gives D <= 1/126.  Checks exactly, for
D = 1/126 and D = -1/126, that some t = (5m + 1)/5, m <= 4, is lonely (all readings at distance >= 1/6), and
the first such m; and, for comparison, D = 1/20 (outside the budget)."""
import math
from fractions import Fraction as F
def dist(x): f = x - math.floor(x); return min(f, 1 - f)
for D in (F(1, 126), F(-1, 126), F(1, 20)):
    rd = [1 + D, F(2), F(3), F(4), F(1, 10)]
    ms = [m for m in range(0, 5) if all(dist(x * F(5 * m + 1, 5)) >= F(1, 6) for x in rd)]
    budget = abs(D) * F(21, 5) <= F(1, 5) - F(1, 6)
    print("D = %-7s within budget: %-5s lonely grid laps m <= 4: %s" % (D, budget, ms))
