"""Check of the colleague note's section 3: at the order-six AP readings 1, 2, 3, 4, 5, the joint clear set of
the first four readings on [1, 5], and the clear set of all five. Exact Fractions."""
from fractions import Fraction as F
from order6_clearset_v1 import clear_set
print("first four (1,2,3,4) on [1,5]:", [(str(a), str(b), str(b - a)) for a, b in clear_set(6, [F(1), F(2), F(3), F(4)], F(1), F(5))])
print("all five (1..5) on [1,5]:", [(str(a), str(b)) for a, b in clear_set(6, [F(i) for i in range(1, 6)], F(1), F(5))])
print("width of a zone of 5:", F(2, 5))
