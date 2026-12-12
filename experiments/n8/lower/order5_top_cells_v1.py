"""Order 5: exact witnesses that the cells dcb (laps 1,1,1) and dcbdc (laps 1,1,1,2,2) come within
eps of their bounds 27/8 and 121/36. Triples are chosen near the closure points; the cascade, its
word and laps, and the brute-force first lonely instant are computed exactly."""
from fractions import Fraction as F
from order5_word_map_v1 import cascade, first_lonely_R

for e in (F(1, 10**3), F(1, 10**5), F(1, 10**7)):
    for name, (b, c, d), bound in (
            ("dcb", (F(16, 9) * (1 + e) ** 3, F(8, 3) * (1 + e) ** 2, 4 * (1 + e)), F(27, 8)),
            ("dcbdc", (F(12, 5), F(36, 11) * (1 + e) ** 2, 4 * (1 + e)), F(121, 36))):
        R, word = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
        ok = first_lonely_R([F(1), b, c, d], R) == R
        w = "".join(x for x, k in word)
        print(f"{name} eps={e}: word {w} laps {tuple(k for x, k in word)} R* = {R}; first lonely: {ok}; "
              f"bound - R* = {float(bound - R):.3e}; below bound: {R < bound}")
