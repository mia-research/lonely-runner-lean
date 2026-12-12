"""Order five: exact check (Fractions, seeded) of the derived inequalities of the s = 2 return case and
of the three-or-fewer-distinct-readings case, against the cascade.

S2 (four distinct readings 1 < b < c < d, the slowest sets no move 1..i): if move i is a return and
s_{i-1} = 2, then i = 3, the word is x y x with y slower than x, x's lap P at move 1 is >= 2,
R_1 < 11/9, R_2 < 11/6 = (22/27)(3/2)^2, and R_3 < 44/21.
T3 (distinct readings {1, y, z}, {1, y} or {1}): the cascade stops within three moves, no move is set by
the reading 1, and the landing is < 9/4; it equals the brute-force first lonely instant.
"""
from fractions import Fraction as F
import math, random, collections

N = 5


def status(x, R):
    y = R * x
    k = math.floor(y / N + F(1, 2))
    return abs(y - N * k) < 1, k


def lonely(xs, R):
    return all(1 <= R * x - N * math.floor(R * x / N) <= 4 for x in xs)


def first_lonely(xs, cap):
    c = sorted({F(N * j + 1) / x for x in xs for j in range(int(cap * x) // N + 2)
                if 1 <= F(N * j + 1) / x <= cap})
    return next((R for R in c if lonely(xs, R)), None)


def cascade(named, maxlen=60):
    R, word, Rs = F(1), [], [F(1)]
    while True:
        best = None
        for n, x in named:
            w, k = status(x, R)
            if w:
                e = F(N * k + 1) / x
                if best is None or e > best[0]:
                    best = (e, n, k, x)
        if best is None:
            return R, word, Rs
        R = best[0]
        word.append((best[1], best[2]))
        Rs.append(R)
        assert len(word) <= maxlen


def rq(lo, hi, den):
    return F(random.randint(int(lo * den) + 1, int(hi * den)), den)


random.seed(20261212)
ORDER = {"b": 1, "c": 2, "d": 3}
# ---- S2 on four distinct readings
n_samples = n_s2 = 0
max_R1 = max_R2 = max_R3 = F(0)
for it in range(120000):
    mode = it % 4
    if mode == 0:
        xs = sorted(rq(1, 12, 1000) for _ in range(3))
    elif mode == 1:
        xs = sorted(rq(1, 60, 1000) for _ in range(3))
    elif mode == 2:   # x near 5P - 1 from above (the P >= 2 first moves)
        P = random.randint(2, 8)
        xs = sorted([5 * P - 1 + rq(0, 2, 10000), rq(1, 5 * P, 1000), rq(1, 5 * P, 1000)])
    else:
        xs = sorted(rq(1, 30, 997) for _ in range(3))
    b, c, d = xs
    if not (1 < b < c < d):
        continue
    n_samples += 1
    named = [("a", F(1)), ("b", b), ("c", c), ("d", d)]
    R, word, Rs = cascade(named)
    assert R == first_lonely([F(1), b, c, d], R)
    seen = []
    for i, (x, k) in enumerate(word, start=1):
        if x == "a":
            break
        if x in seen and len(set(seen)) == 2:
            n_s2 += 1
            assert i == 3 and word[0][0] == x and word[1][0] != x, word
            assert ORDER[word[1][0]] < ORDER[x], word
            P = word[0][1]
            assert P >= 2, word
            assert Rs[1] < F(11, 9) and Rs[2] < F(11, 6) and Rs[3] < F(44, 21), (word, Rs)
            max_R1, max_R2, max_R3 = max(max_R1, Rs[1]), max(max_R2, Rs[2]), max(max_R3, Rs[3])
        seen.append(x)
print(f"S2: {n_samples} four-distinct samples, {n_s2} returns with s_(i-1) = 2; every one is x y x at moves 1-3,"
      f" y slower, P >= 2, R_1 < 11/9, R_2 < 11/6, R_3 < 44/21.")
print(f"    sample maxima (exact): R_1 = {max_R1} ({float(max_R1):.6f} vs 11/9 = {float(F(11, 9)):.6f}),"
      f" R_2 = {max_R2} ({float(max_R2):.6f} vs 11/6 = {float(F(11, 6)):.6f}),"
      f" R_3 = {max_R3} ({float(max_R3):.6f} vs 44/21 = {float(F(44, 21)):.6f})")

# ---- T3: three or fewer distinct readings (ties)
n_t = 0
maxland = F(0)
maxlen = 0
words = collections.Counter()
for it in range(80000):
    mode = it % 3
    y = rq(1, [12, 60, 30][mode], [1000, 1000, 997][mode])
    z = rq(1, [12, 60, 30][mode], [1000, 1000, 997][mode])
    if it % 7 == 0:
        z = y   # two distinct readings
    if it % 11 == 0 and mode == 2:
        P = random.randint(1, 8)
        y = 5 * P - 1 + rq(0, 2, 10000)
    ds = sorted({F(1), y, z})
    if ds[0] != 1:
        continue
    n_t += 1
    named = [(n, x) for n, x in zip("ayz", ds)]
    R, word, Rs = cascade(named)
    assert all(n != "a" for n, _ in word)
    assert len(word) <= 3 and R < F(9, 4), (ds, word, R)
    assert R == first_lonely(ds, R)
    maxland = max(maxland, R)
    maxlen = max(maxlen, len(word))
    words["".join(n for n, _ in word) or "-"] += 1
print(f"T3: {n_t} samples with at most three distinct readings: every cascade stops within {maxlen} moves,"
      f" the reading 1 sets no move, landing < 9/4; max landing {maxland} = {float(maxland):.6f}.")
print("    words:", dict(sorted(words.items())))
print("All asserts passed (exact).")
