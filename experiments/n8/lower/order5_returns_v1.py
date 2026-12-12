"""Order 5: every return move of the cascade on the strict samples, exact.

A return is a move whose setter x has set before (previous lap P, new lap K). For each class
(reading rank, P, K, letters between the two settings) report the count and the largest ratio
R / (3/2)^s, s = distinct setters so far. Also the largest ratio of the instant BEFORE the return
to the bound, which is the slack a return consumes. Exact maxima are printed as Fractions; the class
table prints floats for display. Also counts returns at lap >= 3 by readings whose first setting
(not only the previous one) was at lap 1."""
from fractions import Fraction as F
import collections
from order5_word_map_v1 import cascade
from order5_grammar_v1 import samples

cls = collections.defaultdict(lambda: [0, F(0), F(0)])
firstlap1_to3 = []
top_before = [F(0), None]
top_ret = [F(0), None]
for b, c, d in samples():
    named = {"a": F(1), "b": b, "c": c, "d": d}
    R, word = cascade(list(named.items()))
    seen, last, first = set(), {}, {}
    prevR = F(1)
    for i, (x, k) in enumerate(word):
        Ri = F(5 * k + 1) / named[x]
        if x in seen:
            P = word[last[x]][1]
            P0 = word[first[x]][1]
            bound = F(3, 2) ** len(seen)
            if P0 == 1 and k >= 3:
                firstlap1_to3.append((b, c, d, "".join(w for w, _ in word)))
            if prevR / bound > top_before[0]:
                top_before[0], top_before[1] = prevR / bound, (b, c, d, "".join(w for w, _ in word), i)
            if Ri / bound > top_ret[0]:
                top_ret[0], top_ret[1] = Ri / bound, (b, c, d, "".join(w for w, _ in word), i)
            sep = "".join(w for w, _ in word[last[x] + 1:i])
            key = (x, P, k, sep)
            e = cls[key]
            e[0] += 1
            e[1] = max(e[1], Ri / bound)
            e[2] = max(e[2], prevR / bound)
        seen.add(x)
        first.setdefault(x, i)
        last[x] = i
        prevR = Ri
print("return classes (reading, prev lap P, lap K, between): count, max R/(3/2)^s, max R_before/(3/2)^s")
for key, (n, r, rb) in sorted(cls.items(), key=lambda kv: -kv[1][1])[:40]:
    print(f"  {key}: {n}, {float(r):.5f}, {float(rb):.5f}")
print("classes:", len(cls))
print(f"exact max of R_before/(3/2)^s over all returns: {top_before[0]} = {float(top_before[0]):.7f} at {top_before[1]}")
print(f"  compare 22/27 = {float(F(22, 27)):.7f}; below 22/27: {top_before[0] < F(22, 27)}")
print(f"exact max of R/(3/2)^s over all returns: {top_ret[0]} = {float(top_ret[0]):.7f} at {top_ret[1]}")
print(f"returns at lap >= 3 by a reading whose FIRST setting was at lap 1: {len(firstlap1_to3)}")
