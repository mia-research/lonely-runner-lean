"""Exact inputs for the colleague test list (docs/n8/lower/ORDER6_COLLEAGUE_TESTS_v1.md).
Writes, as exact fractions (one input per line, readings 1, b, c, d, e):
  exceptions35.txt   the 35 common-piece exceptions of order6_common_piece_rule10_v2 (11 from E1067, 24 ratio probe)
  chain_uncovered_b8.txt, chain_uncovered_b1e6.txt   inputs no cone of order6_chain_cover_v1 covers
     (seed 1, b log-uniform in [1, 8] and [1, 1e6], ratios log-uniform in [1, 50], 20,000 draws each)."""
import os, sys, random, math
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__)); up = os.path.dirname(here)
sys.path.insert(0, up)
src = open(os.path.join(up, 'order6_common_piece_rule10_v2.py')).read().split('print("%d inputs')[0]
cwd = os.getcwd(); os.chdir(up); ns = {}; exec(src, ns); os.chdir(cwd)
with open(os.path.join(here, 'exceptions35.txt'), 'w') as f:
    f.write("# source b c d e   (reading 1 implicit)\n")
    for b, c, d, tag in ns['inputs']:
        f.write("%s %s %s %s e:not-fixed\n" % (tag, b, c, d))
cc = open(os.path.join(up, 'order6_chain_cover_v1.py')).read()
cones_src = cc[cc.index("def cones"):cc.index("random.seed")]
exec(cones_src, ns)
random.seed(1)
lg = lambda lo, hi: F(math.exp(random.uniform(math.log(lo), math.log(hi)))).limit_denominator(10**6)
for bmax, name in ((8, 'chain_uncovered_b8.txt'), (10**6, 'chain_uncovered_b1e6.txt')):
    rows = []
    for _ in range(20000):
        b = lg(1, bmax); c = b * lg(1, 50); d = c * lg(1, 50); e = d * lg(1, 50)
        if not ns['cones'](b, c, d, e): rows.append((b, c, d, e))
    with open(os.path.join(here, name), 'w') as f:
        f.write("# b c d e (reading 1 implicit); %d inputs\n" % len(rows))
        for r in rows: f.write(" ".join(str(x) for x in r) + "\n")
    print(name, len(rows))
print("exceptions35.txt", len(ns['inputs']))
