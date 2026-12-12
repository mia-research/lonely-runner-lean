"""Order 5: list the walls found by order5_integer_walls_v1 (integer readings up to NMAX, gcd 1,
every lonely instant in one period a singleton), with every lonely instant and its pinners.
Exact Fractions.
"""
import sys, itertools, math
from order5_integer_walls_v1 import components, pin

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 60
n = 0
for K in itertools.combinations_with_replacement(range(1, NMAX + 1), 4):
    if math.gcd(*K) != 1:
        continue
    c = components(K)
    if c and all(a == b for a, b in c):
        n += 1
        print(f"wall K={K}: lonely instants in (0,1) with (lower, upper) pinners: "
              f"{[(str(t), sorted(pin(K, t)[0]), sorted(pin(K, t)[1])) for t, _ in c]}")
print(f"NMAX={NMAX}: {n} walls")
