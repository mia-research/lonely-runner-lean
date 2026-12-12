"""Order 4: exact map of the cascade's words over the readings plane.

Subject readings (sizes) 1 <= r <= s in units of d_min (m = 1). R = 4*m*t. A reading x is in the way
at R when R*x is within 1 of a multiple of 4; exit (4k+1)/x. Cascade: start R = 1, move to the
largest exit, land when none is in the way (D3 at n = 4).

For each (r, s) record the word: the sequence of setters ('r' = middle reading, 's' = fast reading)
with their lap index k, and the landing R*. Check landing == brute-force first lonely instant
(threshold 1/4) and that the landing is lonely. Exact Fractions throughout.
"""
from fractions import Fraction as F
import math, random, collections, sys


def cd(x):
    f = x - math.floor(x)
    return min(f, 1 - f)


Q = F(1, 4)


def lonely_R(xs, R):  # R = 4t with m = 1
    t = R / 4
    return all(cd(x * t) >= Q for x in xs)


def first_lonely_R(xs):
    cands = []
    for x in xs:
        for j in range(0, math.floor(x * 1) + 3):
            R = F(4 * j + 1) / x
            if R <= 4:
                cands.append(R)
    for R in sorted(set(cands)):
        if R > 0 and lonely_R(xs, R):
            return R
    raise RuntimeError("none in (0, 4]")


def in_way(x, R):
    y = R * x
    k = round(y / 4)
    return abs(y - 4 * k) < 1, k


def cascade(r, s):
    named = [("m", F(1)), ("r", r), ("s", s)]
    R = F(1)
    word = []
    while True:
        best = None
        for name, x in named:
            w, k = in_way(x, R)
            if w:
                e = F(4 * k + 1) / x
                if best is None or e > best[0]:
                    best = (e, name, k)
        if best is None:
            return R, word
        R = best[0]
        word.append((best[1], best[2]))
        if len(word) > 20:
            raise RuntimeError("long word")


def run(samples):
    words = collections.Counter()
    fails = []
    examples = {}
    for r, s in samples:
        R, word = cascade(r, s)
        fl = first_lonely_R([F(1), r, s])
        ok = (R == fl) and lonely_R([F(1), r, s], R)
        key = "".join(n for n, k in word) or "-"
        words[key] += 1
        examples.setdefault(key, []).append((r, s, word, R))
        if not ok:
            fails.append((r, s, word, R, fl))
    return words, fails, examples


def main():
    random.seed(4)
    samples = set()
    # grid
    for a in range(1, 241):
        for b in range(a, 241):
            samples.add((F(a, 20), F(b, 20)))
    # random rationals, wider
    for _ in range(20000):
        r = F(random.randint(20, 4000), random.randint(1, 60)) / 20 + 1
        s = r + F(random.randint(0, 4000), random.randint(1, 60)) / 20
        if r >= 1:
            samples.add((r, s))
    samples = [(r, s) for r, s in samples if 1 <= r <= s]
    words, fails, ex = run(samples)
    print(f"samples: {len(samples)}; landing != first lonely: {len(fails)}")
    for f in fails[:5]:
        print("  FAIL", f)
    print("words (setter sequence; m never sets a move if count shows no 'm'):")
    for w, c in words.most_common():
        print(f"  {w:8s} {c}")
    # does the slow reading m ever set a move? does any word repeat a setter consecutively?
    print("max word length:", max(len(w) if w != '-' else 0 for w in words))
    for w in sorted(ex, key=len):
        r, s, word, R = ex[w][0]
        print(f"  example {w}: r={r}, s={s}, word={word}, R*={R}")


if __name__ == "__main__":
    main()
