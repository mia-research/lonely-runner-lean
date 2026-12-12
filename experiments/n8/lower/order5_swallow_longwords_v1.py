"""Order 5: the 13 long-word triples of order5_long_word_trace_v1 read through the component rule.

For each triple: components of K (readings 1, b, c clear) in [1, 4] in order; each is exposed (d clear
at its left end, or d's active zone exits inside it) or swallowed by one d-zone (lap listed). The
first exposed point must equal the cascade landing. Reports the number of swallowed components and
their d-laps next to the word. Exact Fractions.
"""
from fractions import Fraction as F
import re
from order5_word_map_v1 import in_way
from order5_cluster_chain_v1 import cascade
from order5_swallow_example_v1 import comps, clear

N = 5


def rule(b, c, d):
    sw = []
    for L, U in comps([F(1), b, c], F(1), F(4)):
        if clear(d, L):
            return L, sw
        w, j = in_way(d, L)
        E = F(N * j + 1) / d
        if E <= U:
            return E, sw
        sw.append(j)
    return None, sw


def main():
    txt = open("order5_long_word_trace_v1.out").read()
    for m in re.finditer(r"^word (\w+) laps (\[[^\]]*\])\s+b=(\S+) ~\S+\s+c=(\S+) ~\S+\s+d=(\S+) ~\S+", txt, re.M):
        w, laps, b, c, d = m.groups()
        b, c, d = F(b), F(c), F(d)
        p, sw = rule(b, c, d)
        R, word = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
        print(f"{w:11s} d/c={float(d / c):.3f}  swallowed {len(sw)} at d-laps {sw}; first exposed "
              f"{p} == cascade landing: {p == R}")


if __name__ == "__main__":
    main()
