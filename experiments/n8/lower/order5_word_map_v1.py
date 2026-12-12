"""Order 5: exact map of the cascade's words over the readings space.

Subject readings (sizes) 1 <= b <= c <= d in units of d_min. R = 5*t. A reading x is in the way at R
when R*x is within 1 of a multiple of 5 (circDist(x t) < 1/5); its exit is (5k+1)/x. Cascade (D3 at
n = 5): start R = 1, move to the largest exit among readings in the way, land when none is.

For each triple: the word (setters with laps) and landing R*. Check landing == brute-force first
lonely instant (threshold 1/5) and that the landing is lonely: the brute force enumerates every
candidate left end (5j+1)/x in [1, R*] and reports the least lonely one. Exact Fractions throughout.
"""
from fractions import Fraction as F
import math, random, collections

N = 5


def cdist(x):
    f = x - math.floor(x)
    return min(f, 1 - f)


def lonely_R(xs, R):
    return all(cdist(x * R / N) >= F(1, N) for x in xs)


def first_lonely_R(xs, cap):
    cands = set()
    for x in xs:
        j = 0
        while True:
            R = F(N * j + 1) / x
            if R > cap:
                break
            if R >= 1:
                cands.add(R)
            j += 1
    for R in sorted(cands):
        if lonely_R(xs, R):
            return R
    return None


def in_way(x, R):
    y = R * x
    k = round(y / N)
    return abs(y - N * k) < 1, k


def cascade(named):
    R = F(1)
    word = []
    while True:
        best = None
        for name, x in named:
            w, k = in_way(x, R)
            if w:
                e = F(N * k + 1) / x
                if best is None or e > best[0] or (e == best[0] and x > best[3]):
                    best = (e, name, k, x)
        if best is None:
            return R, word
        R = best[0]
        word.append((best[1], best[2]))
        if len(word) > 30:
            raise RuntimeError("long word")


def run(samples):
    words = collections.Counter()
    fails, examples = [], {}
    maxR = (F(0), None)
    laps = collections.Counter()
    for b, c, d in samples:
        named = [("a", F(1)), ("b", b), ("c", c), ("d", d)]
        R, word = cascade(named)
        fl = first_lonely_R([F(1), b, c, d], R)
        ok = (R == fl) and lonely_R([F(1), b, c, d], R)
        key = "".join(n for n, k in word) or "-"
        words[key] += 1
        laps[(key, tuple(k for n, k in word))] += 1
        examples.setdefault(key, (b, c, d, word, R))
        if R > maxR[0]:
            maxR = (R, (b, c, d, key))
        if not ok:
            fails.append((b, c, d, key, R, fl))
    return words, fails, examples, maxR, laps


def main():
    random.seed(5)
    samples = set()
    S = 10
    for i in range(S, 8 * S + 1):
        for j in range(i, 8 * S + 1):
            for k in range(j, 8 * S + 1):
                samples.add((F(i, S), F(j, S), F(k, S)))
    for _ in range(40000):
        b = 1 + F(random.randint(0, 2000), random.randint(1, 97)) % 20
        c = b + F(random.randint(0, 2000), random.randint(1, 97)) % 20
        d = c + F(random.randint(0, 2000), random.randint(1, 97)) % 20
        samples.add((b, c, d))
    samples = sorted(samples)
    words, fails, ex, maxR, laps = run(samples)
    print(f"samples: {len(samples)}; landing != first lonely: {len(fails)}")
    for f in fails[:10]:
        print("  FAIL", f)
    print(f"max landing R*: {maxR[0]} = {float(maxR[0]):.6f} at {maxR[1]}")
    print("words (a = slowest reading 1, b <= c <= d the others):")
    for w, c in words.most_common():
        print(f"  {w:10s} {c}")
    print("max word length:", max(len(w) if w != '-' else 0 for w in words))
    for w in sorted(ex, key=lambda s: (len(s), s)):
        b, c, d, word, R = ex[w]
        print(f"  example {w}: b={b}, c={c}, d={d}, word={word}, R*={R}")
    print("lap patterns per word (top 40):")
    for (w, lp), c in laps.most_common(40):
        print(f"  {w:10s} {lp} {c}")


if __name__ == "__main__":
    main()
