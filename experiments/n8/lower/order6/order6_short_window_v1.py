"""Witness for the short-window obstruction: three fast readings c, d, e whose offsets near R0 = 3 sit at
0, 2, 4 (mod 6) plus a perturbation, so that no instant in a window around R0 clears all three.  Exact."""
from fractions import Fraction as F
from order6_clearset_v1 import clear_set
c = F(100); d = c + F(2, 3); e = c + F(4, 3) + F(1, 300)
lo, hi = F(3) - F(1, 20), F(3) + F(1, 20)
cs = clear_set(6, [c, d, e], lo, hi)
print("readings c=%s d=%s e=%s; window [%s, %s] (length 1/10, %s turns of c)" % (c, d, e, lo, hi, float((hi - lo) * c / 6)))
print("common clear set of c, d, e in the window:", cs)
w = clear_set(6, [c, d, e], hi, F(5))
print("first common clear piece after the window:", (w[0][0], w[0][1]) if w else None, "(wait from window end: %.4f)" % float(w[0][0] - hi) if w else "")
