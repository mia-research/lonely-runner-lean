"""One example, exact (Fraction).  Order six, threshold 1/6.
Base: speeds (1,2,3,4,5,6), the AP; at t = L + u/6, u in {1, 5}, runner k sits at slot ku/6 and every pair is
>= 1/6 apart (a global isolation event); grand return at t = 1.
Off-slot example: (1,2,3,4,5,9+eps).  Runner 9 shares runner 3's slot at every u/6 (9u/6 = 3u/6 + u); slot 0 is
empty at u = 1 and u = 5.  eps != 0 breaks the grand return; per lap the off runner's phase at a fixed event moves by eps.
Reports, for eps in a list:
 (A) events L + u/6 (L < LMAX): position of the off runner, its distance to slot 0 and to runner 3, and which runners
     are isolated (>= 1/6 from all others) at the event;
 (B) the first instant at which all six runners are pairwise >= 1/6 apart (global isolation), if found before TMAX;
 (C) for each runner as subject: first lonely instant, the cascade's landing from t = 1/(6 d_min) and its setter word.
"""
import math, sys
from fractions import Fraction as F
def cd(x): f = x - math.floor(x); return min(f, 1 - f)
N = 6; TH = F(1, N)
def lonely(ds, t): return all(cd(d * t) >= TH for d in ds)
def first_lonely(ds, T):
    cands = sorted({F(N * j + 1, N) / d for d in ds for j in range(0, math.ceil(T * d) + 1) if F(N * j + 1, N) / d <= T})
    for t in cands:
        if t > 0 and lonely(ds, t): return t
    return None
def next_open(d, t):
    return (math.ceil(d * t - TH) + TH) / d
def cascade(ds, cap=100000):
    t = 1 / (N * min(ds)); word = []
    for _ in range(cap):
        blk = [d for d in ds if cd(d * t) < TH]
        if not blk: return t, word
        opens = {d: next_open(d, t) for d in blk}
        m = max(opens.values()); setter = max(d for d in blk if opens[d] == m)
        word.append(setter); t = m
    return None, word
def pair_ok(v, t): return all(cd((v[i] - v[j]) * t) >= TH for i in range(len(v)) for j in range(i + 1, len(v)))
def first_global(v, T):
    ds = sorted({abs(v[i] - v[j]) for i in range(len(v)) for j in range(i + 1, len(v))})
    return first_lonely(ds, T)
def iso_at(v, t): return [v[i] for i in range(len(v)) if all(cd((v[i] - v[j]) * t) >= TH for j in range(len(v)) if j != i)]
def show(v, label, LMAX, T):
    print(f"=== {label}: speeds {[str(x) for x in v]}")
    off = v[-1]
    for L in range(LMAX):
        for u in (1, 5):
            t = L + F(u, N); pos = (off * t) % 1
            print(f"  event t = {L} + {u}/6: off runner at {pos} (slot 0 distance {cd(off * t)}, to runner 3 {cd((off - 3) * t)}); isolated: {[str(x) for x in iso_at(v, t)]}")
    g = first_global(v, T)
    print(f"  first global isolation (all pairs >= 1/6) up to t = {T}: {g}" + (f" = lap {math.floor(g)} + {g - math.floor(g)}" if g else ""))
    for i, s in enumerate(v):
        ds = sorted({abs(x - s) for j, x in enumerate(v) if j != i})
        fl = first_lonely(ds, T); land, word = cascade(ds)
        ws = " ".join(str(w) for w in word)
        print(f"  subject {s}: readings {[str(d) for d in ds]}; first lonely {fl}; cascade lands {land}; moves {len(word)}; setters {ws if len(word) <= 12 else ws[:120] + ' ...'}")
show([F(k) for k in (1, 2, 3, 4, 5, 6)], "base AP", 2, F(3))
show([F(k) for k in (1, 2, 3, 4, 5, 9)], "resonant, eps = 0", 2, F(3))
for eps in (F(1, 50), F(-1, 50), F(1, 500), F(-1, 500)):
    show([F(k) for k in (1, 2, 3, 4, 5)] + [9 + eps], f"eps = {eps}", 3, F(40))
