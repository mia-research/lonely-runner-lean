"""Order 5: the window law at every visited instant, exact.

For every strict triple of order5_grammar_v1.samples(): along the cascade from R = 1, check
  R_i < (3/2)^(s_i)   where s_i = number of distinct setters among moves 1..i,
and report the largest ratio R_i / (3/2)^(s_i), split by whether move i is a return (its setter has
set before). Exact Fractions."""
from fractions import Fraction as F
from order5_word_map_v1 import cascade
from order5_grammar_v1 import samples

worst = {False: (F(0), None), True: (F(0), None)}
viol = 0
n = 0
for b, c, d in samples():
    named = {"a": F(1), "b": b, "c": c, "d": d}
    R, word = cascade(list(named.items()))
    seen = set()
    for i, (x, k) in enumerate(word):
        ret = x in seen
        seen.add(x)
        Ri = F(5 * k + 1) / named[x]
        ratio = Ri / F(3, 2) ** len(seen)
        n += 1
        if ratio >= 1:
            viol += 1
        if ratio > worst[ret][0]:
            worst[ret] = (ratio, (b, c, d, "".join(w for w, _ in word), i))
print(f"visited instants after a move: {n}; violations of R_i < (3/2)^s_i: {viol}")
for ret in (False, True):
    r, w = worst[ret]
    print(f"  largest ratio, {'return' if ret else 'first setting'} moves: {r} = {float(r):.6f} at {w}")
