"""Order 4: per-word statistics from order4_word_map_v1 (exact): sup of landing R*, lap patterns,
and the slow-window check (R* < 3)."""
import collections, importlib.util, sys
spec = importlib.util.spec_from_file_location("wm", "order4_word_map_v1.py"); wm = importlib.util.module_from_spec(spec); spec.loader.exec_module(wm)
from fractions import Fraction as F
import random
random.seed(4)
samples=set()
for a in range(1,241):
    for b in range(a,241): samples.add((F(a,20),F(b,20)))
for _ in range(20000):
    r = F(random.randint(20,4000),random.randint(1,60))/20+1
    s = r + F(random.randint(0,4000),random.randint(1,60))/20
    samples.add((r,s))
supR=collections.defaultdict(lambda:F(0)); laps=collections.defaultdict(collections.Counter)
arg=collections.defaultdict(lambda:None)
for r,s in samples:
    if not (1<=r<=s): continue
    R,word=wm.cascade(r,s)
    w="".join(n for n,k in word) or "-"
    if R>supR[w]: supR[w]=R; arg[w]=(r,s,word)
    if w=="srs" or w=="sr": laps[w][tuple(k for n,k in word)]+=1
for w in supR: print(f"{w:4s} sup R* = {float(supR[w]):.6f} at {arg[w]}")
for w in laps: print(w, "lap patterns (top):", laps[w].most_common(8))
