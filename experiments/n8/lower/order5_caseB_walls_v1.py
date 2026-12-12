"""Order 5: which integer reading vectors (1 <= K <= 60, gcd 1) have every unit residue mod 5 once
(case B of the unit-residue theorem; case A always has an interior lonely instant), and which of
those are walls (no interior lonely instant in a period). Also the external notes' seventh wall,
(24/5, 2, 6/5, 16/5) = (2/5)(12, 5, 3, 8): its full-period lonely components. Exact Fractions.
"""
import itertools, math
from order5_integer_walls_v1 import components

nB = interior = 0
walls = []
for K in itertools.combinations_with_replacement(range(1, 61), 4):
    if math.gcd(*K) != 1 or sorted(k % 5 for k in K) != [1, 2, 3, 4]:
        continue
    nB += 1
    c = components(K)
    if any(a < b for a, b in c):
        interior += 1
    else:
        walls.append(K)
print(f"case B vectors up to 60: {nB}; with an interior lonely instant: {interior}; walls: {walls}")
K = (3, 5, 8, 12)
print(f"seventh wall as integers {K}: residues {[k % 5 for k in K]}; non-singleton components in a period: "
      f"{[(str(a), str(b)) for a, b in components(K) if a < b]}")
