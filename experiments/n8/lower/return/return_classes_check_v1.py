"""Order five: the pre-return bound by separator class, exact on seeded random rational readings.

For every return (move i set by a reading x that set before) on four distinct readings 1 < b < c < d
with the slowest setting no move: class = (x, s_{i-1}, separator letters).  Reports per class the count
and the exact maximum of R_{i-1} / ((22/27)(3/2)^{s_{i-1}}) with its witness, and per class whether the
bound fails on some sample.  Also the exact maximum of the landing and of R_i/(3/2)^{s_i}.
A sample is not a proof: this table is [T exact] on the samples only.
"""
from fractions import Fraction as F
import math, random, collections

N = 5


def status(x, R):
    y = R * x
    k = math.floor(y / N + F(1, 2))
    return abs(y - N * k) < 1, k


def cascade(named, maxlen=400):
    """Same cascade as return_s2_ties_check_v1.py: start R = 1, move to the largest in-way exit."""
    R, word, Rs = F(1), [], [F(1)]
    while True:
        best = None
        for n, x in named:
            w, k = status(x, R)
            if w:
                e = F(N * k + 1) / x
                if best is not None and e == best[0]:
                    raise ValueError("exit tie")
                if best is None or e > best[0]:
                    best = (e, n, k, x)
        if best is None:
            return R, word, Rs
        R = best[0]
        word.append((best[1], best[2]))
        Rs.append(R)
        assert len(word) <= maxlen

random.seed(4242)


def rq(lo, hi, den):
    return F(random.randint(int(lo * den) + 1, int(hi * den)), den)


def samples(n):
    for it in range(n):
        m = it % 5
        if m == 0:
            xs = [rq(1, 12, 1000) for _ in range(3)]
        elif m == 1:
            xs = [rq(1, 60, 1000) for _ in range(3)]
        elif m == 2:      # largest reading just above 5P - 1 (first move at lap P >= 2)
            P = random.randint(2, 6)
            xs = [5 * P - 1 + rq(0, 1, 10000), rq(1, 5, 10000), rq(1, 5, 10000)]
        elif m == 3:      # bunched readings at a large size
            base = rq(2, 40, 100)
            xs = [base * (1 + rq(0, F(1, 5), 10000)) for _ in range(3)]
        else:
            xs = [rq(1, 25, 997) for _ in range(3)]
        xs = sorted(xs)
        if 1 < xs[0] < xs[1] < xs[2]:
            yield xs


cls = collections.defaultdict(lambda: [0, F(0), None])
maxland, maxlaw = (F(0), None), (F(0), None)
n = 0
ties = 0
for b, c, d in samples(150000):
    try:
        R, word, Rs = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
    except ValueError:
        ties += 1      # two in-way readings with the same exit: setter ambiguous; excluded
        continue
    n += 1
    assert all(x != "a" for x, _ in word)
    if R > maxland[0]:
        maxland = (R, (b, c, d, word))
    seen, last = [], {}
    for i, (x, k) in enumerate(word, start=1):
        s = len(set(seen))
        if x in seen:
            ratio = Rs[i - 1] / (F(22, 27) * F(3, 2) ** s)
            sep = "".join(w for w, _ in word[last[x]:i - 1])
            e = cls[(x, s, sep)]
            e[0] += 1
            if ratio > e[1]:
                e[1], e[2] = ratio, (b, c, d, "".join(f"{w}{q}" for w, q in word), i)
        seen.append(x)
        last[x] = i
        law = Rs[i] / F(3, 2) ** len(set(seen))
        if law > maxlaw[0]:
            maxlaw = (law, (b, c, d, "".join(f"{w}{q}" for w, q in word), i))
print(f"{n} four-distinct samples (seed 4242) without an exit tie ({ties} with an exit tie excluded); a sets no move.")
print("class (x, s_(i-1), separator): count, exact max of R_(i-1)/((22/27)(3/2)^s) [float display], status on samples")
for key, (cnt, r, w) in sorted(cls.items(), key=lambda kv: -kv[1][1]):
    print(f"  {key}: {cnt}, {r} [{float(r):.6f}], {'FAILS' if r >= 1 else 'below 1'}")
    print(f"      witness b, c, d = {w[0]}, {w[1]}, {w[2]}; word {w[3]}; return at move {w[4]}")
print(f"max landing: {maxland[0]} [{float(maxland[0]):.6f}] at {maxland[1][:3]} word "
      + "".join(f"{w}{q}" for w, q in maxland[1][3]))
print(f"max R_i/(3/2)^s_i over all moves: {maxlaw[0]} [{float(maxlaw[0]):.6f}] at {maxlaw[1]}")
