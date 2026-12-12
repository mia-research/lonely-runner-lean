"""Order five: exact check (Fractions, seeded) of the derived inequalities of the two counterexample cells.

Cell A, word d2 c1 b1 d5 c2 d6, instants 1, 11/d, 6/c, 6/b, 26/d, 11/c, 31/d.  Derived conditions
(sufficient for the word; the in-way ones are also necessary):
  in way:  9 < d < 11;  4d/11 < c < 6d/11;  2c/3 < b;  4 < d/b < 13/3;  9/26 < c/d < 11/26;  29/11 < d/c < 31/11
  clear:   c <= 4 (so b, c clear at R = 1);  b <= 4d/11 (b clear at 11/d);  d/c >= 8/3 (d clear at 6/c);
           b/c <= 9/11 (b clear at 11/c); the other clearances follow from these.
  consequences: R_4 = 26/d < 26/9, R_5 = 11/c < 121/36 (c > 4d/11 > 36/11), R* = 31/d < 31/9.
Cell B, word d2 c1 d3 b1 c2 d6, instants 1, 11/d, 6/c, 16/d, 6/b, 11/c, 31/d.  Derived conditions:
  in way:  9 < d < 11;  4d/11 < c < 6d/11;  7/3 < d/c < 8/3;  d/4 < b < 3d/8;  3/2 < c/b < 11/6;  29/11 < d/c < 31/11
  clear:   c <= 4;  b <= 4d/11;  b <= 2c/3 (b clear at 6/c);  d/b in (8/3, 19/6] or [7/2, 4) (d clear at 6/b);
           b/d <= 9/31 or b/d >= 11/31 (b clear at 31/d).
  consequences: R_5 = 11/c < 88/27 (c > 3d/8 > 27/8), R* = 31/d < 31/9.
Checks: (1) every sampled triple meeting a cell's conditions has that word and those instants, and the
consequences hold; (2) every sampled triple whose cascade has that word meets the in-way conditions.
"""
from fractions import Fraction as F
import math, random

N = 5


def status(x, R):
    y = R * x
    k = math.floor(y / N + F(1, 2))
    return abs(y - N * k) < 1, k


def cascade(named):
    R, word, Rs = F(1), [], [F(1)]
    while True:
        best = None
        for n, x in named:
            w, k = status(x, R)
            if w:
                e = F(N * k + 1) / x
                if best is None or e > best[0]:
                    best = (e, n, k)
        if best is None:
            return word, Rs
        R = best[0]
        word.append(f"{best[1]}{best[2]}")
        Rs.append(R)


def condA_way(b, c, d):
    return (9 < d < 11 and F(4, 11) * d < c < F(6, 11) * d and F(2, 3) * c < b and 4 < d / b < F(13, 3)
            and F(9, 26) < c / d < F(11, 26) and F(29, 11) < d / c < F(31, 11))


def condA(b, c, d):
    return condA_way(b, c, d) and c <= 4 and b <= F(4, 11) * d and d / c >= F(8, 3) and b / c <= F(9, 11)


def condB_way(b, c, d):
    return (9 < d < 11 and F(4, 11) * d < c < F(6, 11) * d and F(7, 3) < d / c < F(8, 3) and d / 4 < b < F(3, 8) * d
            and F(3, 2) < c / b < F(11, 6) and F(29, 11) < d / c < F(31, 11))


def condB(b, c, d):
    q = d / b
    return (condB_way(b, c, d) and c <= 4 and b <= F(4, 11) * d and b <= F(2, 3) * c
            and (F(8, 3) < q <= F(19, 6) or F(7, 2) <= q < 4) and (b / d <= F(9, 31) or b / d >= F(11, 31)))


random.seed(9185)
stats = {"A_suff": 0, "A_nec": 0, "B_suff": 0, "B_nec": 0, "n": 0}
for it in range(400000):
    if it % 2 == 0:
        b = F(random.randint(20000, 26000), 10000)
        c = F(random.randint(32000, 40000), 10000)
        d = F(random.randint(90000, 96000), 10000)
    else:
        b = F(random.randint(10001, 50000), 10000)
        c = F(random.randint(10001, 60000), 10000)
        d = F(random.randint(80000, 110000), 10000)
    if not (1 < b < c < d):
        continue
    stats["n"] += 1
    word, Rs = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
    w = "".join(word)
    if condA(b, c, d):
        stats["A_suff"] += 1
        assert w == "d2c1b1d5c2d6", (b, c, d, w)
        assert Rs == [1, 11 / d, 6 / c, 6 / b, 26 / d, 11 / c, 31 / d]
        assert Rs[4] < F(26, 9) and Rs[5] < F(121, 36) and Rs[6] < F(31, 9)
    if w == "d2c1b1d5c2d6":
        stats["A_nec"] += 1
        assert condA_way(b, c, d), (b, c, d)
    if condB(b, c, d):
        stats["B_suff"] += 1
        assert w == "d2c1d3b1c2d6", (b, c, d, w)
        assert Rs == [1, 11 / d, 6 / c, 16 / d, 6 / b, 11 / c, 31 / d]
        assert Rs[5] < F(88, 27) and Rs[6] < F(31, 9)
    if w == "d2c1d3b1c2d6":
        stats["B_nec"] += 1
        assert condB_way(b, c, d), (b, c, d)
print(f"{stats['n']} triples (seed 9185).")
print(f"Cell A: {stats['A_suff']} meet the derived conditions, all with word d2c1b1d5c2d6, instants"
      f" 1, 11/d, 6/c, 6/b, 26/d, 11/c, 31/d, and R_4 < 26/9, R_5 < 121/36, R* < 31/9;"
      f" {stats['A_nec']} have the word, all meet the in-way conditions.")
print(f"Cell B: {stats['B_suff']} meet the derived conditions, all with word d2c1d3b1c2d6, instants"
      f" 1, 11/d, 6/c, 16/d, 6/b, 11/c, 31/d, and R_5 < 88/27, R* < 31/9;"
      f" {stats['B_nec']} have the word, all meet the in-way conditions.")
print("All asserts passed (exact).")
