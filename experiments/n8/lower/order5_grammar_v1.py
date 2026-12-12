"""Order 5: word grammar from the exact cascade (imports the cascade of order5_word_map_v1.py).

Strict readings 1 < b < c < d only (so speed order is unambiguous). For every word:
- W1 check: no x y x with y faster than x (SmallOrders.WordRules.no_return_after_faster, n >= 4).
- W2 check: no y z y z (SmallOrders.WordRules.no_four_alternation, n >= 4).
- No consecutive repeat (not_inWay_at_own_opening).
- Separators: for each reading x set twice, the setters strictly between consecutive settings.
- Max landing R* per word, and whether R ever reaches 4 (slow reading's window end).
Samples: the map's samples (strict part) plus a dense random sample near the long-word examples.
"""
from fractions import Fraction as F
import random, collections
from order5_word_map_v1 import cascade, first_lonely_R, lonely_R

SPEED = {"b": 1, "c": 2, "d": 3}


def samples():
    random.seed(55)
    out = set()
    S = 10
    for i in range(S + 1, 8 * S + 1):
        for j in range(i + 1, 8 * S + 1):
            for k in range(j + 1, 8 * S + 1):
                out.add((F(i, S), F(j, S), F(k, S)))
    for _ in range(40000):
        b = 1 + F(random.randint(1, 2000), random.randint(1, 97)) % 20
        c = b + F(random.randint(1, 2000), random.randint(1, 97)) % 20
        d = c + F(random.randint(1, 2000), random.randint(1, 97)) % 20
        out.add((b, c, d))
    # dense neighbourhoods of the long-word examples
    seeds = [(F(23, 10), F(17, 5), F(41, 10)), (F(19, 10), F(14, 5), F(41, 10)),
             (F(23, 10), F(41, 10), F(31, 5)), (F(14, 5), F(41, 10), F(51, 10))]
    for b0, c0, d0 in seeds:
        for _ in range(15000):
            e = [F(random.randint(-3000, 3000), 10000) for _ in range(3)]
            out.add((b0 + e[0], c0 + e[1], d0 + e[2]))
    return sorted(t for t in out if 1 < t[0] < t[1] < t[2])


def main():
    W = collections.Counter()
    seps = collections.Counter()
    w1 = w2 = rep = 0
    maxR = {}
    fails = 0
    hit4 = 0
    sm = samples()
    for b, c, d in sm:
        R, word = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
        if first_lonely_R([F(1), b, c, d], R) != R:
            fails += 1
        if R >= 4:
            hit4 += 1
        s = "".join(n for n, k in word)
        if "a" in s:
            print("SLOW READING SETS", b, c, d, word)
        key = s or "-"
        W[key] += 1
        maxR[key] = max(maxR.get(key, F(0)), R)
        for i in range(len(s) - 1):
            if s[i] == s[i + 1]:
                rep += 1
        for i in range(len(s) - 2):
            if s[i] == s[i + 2] and SPEED[s[i + 1]] > SPEED[s[i]]:
                w1 += 1
                print("W1 VIOLATION", b, c, d, word)
        for i in range(len(s) - 3):
            if s[i] == s[i + 2] and s[i + 1] == s[i + 3]:
                w2 += 1
                print("W2 VIOLATION", b, c, d, word)
        last = {}
        for i, x in enumerate(s):
            if x in last:
                seps[(x, s[last[x] + 1:i])] += 1
            last[x] = i
    top = max(maxR.items(), key=lambda kv: kv[1])
    print(f"strict samples: {len(sm)}; landing != first lonely: {fails}; R* >= 4: {hit4}")
    print(f"max R* (exact): {top[1]} on word {top[0]}")
    print(f"consecutive repeats: {rep}; W1 violations: {w1}; W2 violations: {w2}")
    print(f"distinct words: {len(W)}; max length {max(len(w) if w != '-' else 0 for w in W)}")
    for w, cnt in sorted(W.items(), key=lambda kv: (len(kv[0]), kv[0])):
        print(f"  {w:10s} {cnt:7d}  max R* = {float(maxR[w]):.6f}")
    print("separators between consecutive settings of the same reading (reading, between): count")
    for (x, between), cnt in sorted(seps.items()):
        print(f"  {x}: [{between}] {cnt}")


if __name__ == "__main__":
    main()
