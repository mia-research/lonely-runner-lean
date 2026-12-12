"""Order 5: exact trace of the long words (length >= 7) in the grammar sample.

For each triple whose word has length >= 7: the readings, and at every move the instant R, every
reading's value x*R, its nearest multiple 5k, whether it is in the way, and the exit chosen.
Exact Fractions. Imports the cascade of order5_word_map_v1.py and samples of order5_grammar_v1.py.
"""
from fractions import Fraction as F
from order5_word_map_v1 import cascade, in_way, first_lonely_R
from order5_grammar_v1 import samples

N = 5


def trace(b, c, d):
    named = [("a", F(1)), ("b", b), ("c", c), ("d", d)]
    R = F(1)
    lines = []
    while True:
        row = []
        best = None
        for name, x in named:
            w, k = in_way(x, R)
            row.append(f"{name}:{float(x*R):.4f}{'*' if w else ''}(k={k})")
            if w:
                e = F(N * k + 1) / x
                if best is None or e > best[0] or (e == best[0] and x > best[3]):
                    best = (e, name, k, x)
        lines.append(f"  R={str(R):>14s} ~{float(R):.5f}  " + "  ".join(row))
        if best is None:
            return R, lines
        lines.append(f"     -> {best[1]} (lap {best[2]}) exit {best[0]} ~{float(best[0]):.5f}")
        R = best[0]


def main():
    n = 0
    for b, c, d in samples():
        Rs, word = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
        s = "".join(x for x, k in word)
        if len(s) >= 7:
            n += 1
            print(f"word {s} laps {[k for x, k in word]}  b={b} ~{float(b):.4f}  c={c} ~{float(c):.4f}  d={d} ~{float(d):.4f}")
            print(f"  ratios c/b={float(c/b):.4f} d/c={float(d/c):.4f} d/b={float(d/b):.4f}")
            R, lines = trace(b, c, d)
            assert R == Rs and first_lonely_R([F(1), b, c, d], R) == R
            print("\n".join(lines))
    print("long-word triples:", n)


if __name__ == "__main__":
    main()
