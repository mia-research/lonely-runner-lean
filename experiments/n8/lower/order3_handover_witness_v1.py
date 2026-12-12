"""Witness: at n = 3 the hypotheses of slower_clear_after_faster_exit do not give clearance.
x at its own opening (x t = P + 1/3, P = 1), y >= x in the way at t (within 1/3 of Q = 2);
at y's opening t' (y t' = Q + 1/3), x is blocked. Exact Fractions, t = 1."""
from fractions import Fraction as F
import math
def cd(v): f = v - math.floor(v); return min(f, 1 - f)
t = F(1); x = F(4, 3); y = F(5, 3) + F(1, 100)
assert x <= y and x * t == 1 + F(1, 3) and abs(y * t - 2) < F(1, 3)
tp = (2 + F(1, 3)) / y
print(f"x={x}, y={y}, t'={tp}, x*t'={x*tp}, circDist={cd(x*tp)} ({float(cd(x*tp)):.4f}) < 1/3: {cd(x*tp) < F(1,3)}")
