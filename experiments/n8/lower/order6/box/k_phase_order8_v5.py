"""k-phase certificate (E1100), version 5: a Lean-checkable form.
Per (w, c) rectangle: ONE anchor core reading k and candidates tau_a = (n_a - w)/(k + c), n_a = j_a + s_a.
 * Core: each candidate robustly clears the other three core readings (affine in (w, c) after scaling).
 * Extra reading y: put z = y/(k + c).  Then y (tau_a - tau_b) = z (n_a - n_b): the separation of two
   candidates depends only on z and the constant D = n_a - n_b.  If y blocks a and b (circDist(wy + y tau) < 1/8
   at both), then circDist(z D) < 1/4.  So on a z-piece P the blocked set is a clique of the graph
   G(P) = {ab : not (z|D| in [m + 1/4, m + 3/4] for all z in P)}.
 * Family: F = maximal cliques of G(P), over all z-pieces P of the reading's z-range on the rectangle.
 * Check: for K1 in F1, K2 in F2: K1 u K2 != C.  Then some candidate is blocked by neither reading.
Candidates are greedily thinned (Lean wants few).  Exact Fractions.
Usage: python3 k_phase_order8_v5.py CASE [MAXDEPTH] [gate]"""
from fractions import Fraction as F
from math import floor, ceil
from itertools import combinations
import sys, time
R = F(1, 8); Q = F(1, 4)
CASES = {
    "G6P": (2, (-Q, F(0)), (F(1), F(9, 4)), (F(2), F(13, 4))),
    "G6Q": (2, (F(0), Q), (F(3, 4), F(2)), (F(7, 4), F(3))),
    "G7P": (3, (-Q, F(0)), (F(3, 4), F(2)), (F(1), F(9, 4))),
    "G7Q": (3, (F(0), Q), (F(1), F(9, 4)), (F(3, 4), F(2))),
    "G8P": (4, (-Q, F(0)), (F(7, 4), F(3)), (F(3, 4), F(2))),
    "G8Q": (4, (F(0), Q), (F(2), F(13, 4)), (F(1), F(9, 4))),
}
ZP = F(1, 32)   # z-piece width (pieces are [i ZP, (i+1) ZP]); 1/32 first, then 1/128 as a fallback
SLEV = [[R, 1 - R], [R, F(3, 8), F(5, 8), 1 - R], [R + F(i, 16) for i in range(13)]]
def candidates(k0, k, w0, w1, c0, c1, S):
    corners = [(w, c) for w in (w0, w1) for c in (c0, c1)]; out = []
    for s in S:
        for j in range(floor(-1 + w0 - s), ceil(w1 - s + 2 * (k + c1)) + 1):
            n = j + s
            taus = [(n - w) / (k + c) for w, c in corners]
            if min(taus) < 0 or max(taus) > 2: continue
            ok = True
            for k2 in range(k0, k0 + 4):
                if k2 == k: continue
                ph = [w + (k2 + c) * t for (w, c), t in zip(corners, taus)]
                m = floor(min(ph))
                if not (min(ph) >= m + R and max(ph) <= m + 1 - R): ok = False; break
            if ok: out.append(n)
    return sorted(set(out))
def sep(D, z0, z1):
    D = abs(D); a, b = z0 * D, z1 * D; m = floor(a - Q)
    return a >= m + Q and b <= m + 1 - Q
def maxcliques(nodes, adj):
    out = []
    def bk(Rs, P, X):
        if not P and not X: out.append(Rs); return
        for v in list(P):
            bk(Rs | {v}, P & adj[v], X & adj[v]); P = P - {v}; X = X | {v}
    bk(frozenset(), frozenset(nodes), frozenset()); return out
def family(C, zlo, zhi):
    fam = set()
    for i in range(floor(zlo / ZP), ceil(zhi / ZP)):
        z0, z1 = i * ZP, (i + 1) * ZP
        adj = {a: set() for a in range(len(C))}
        for a, b in combinations(range(len(C)), 2):
            if not sep(C[a] - C[b], z0, z1): adj[a].add(b); adj[b].add(a)
        for K in maxcliques(range(len(C)), {a: frozenset(v) for a, v in adj.items()}): fam.add(K)
    return fam
def safe(C, Z1, Z2):
    F1 = family(C, *Z1); F2 = family(C, *Z2); full = frozenset(range(len(C)))
    return all((K1 | K2) != full for K1 in F1 for K2 in F2)
def thin(C, Z1, Z2):
    C = list(C)
    i = 0
    while i < len(C):
        D = C[:i] + C[i + 1:]
        if len(D) >= 3 and safe(D, Z1, Z2): C = D
        else: i += 1
    return C
case = sys.argv[1]; MAXD = int(sys.argv[2]) if len(sys.argv) > 2 else 16; GATE = "gate" in sys.argv
k0, cr, R1, R2 = CASES[case]
st = {"skipped": 0, "nodes": 0, "leaves": [], "unc": []}
t0 = time.time()
def prove(w0, w1, c0, c1, d):
    st["nodes"] += 1
    A = max(abs(c0), abs(c1))
    if GATE and w0 > R + A and w1 < 1 - R - A: st["skipped"] += 1; return
    global ZP
    for zp in (F(1, 32), F(1, 128)):
        ZP = zp
        for S in SLEV:
            for k in range(k0, k0 + 4):
                C = candidates(k0, k, w0, w1, c0, c1, S)
                if len(C) < 3 or len(C) > 24: continue
                Z1 = (R1[0] / (k + c1), R1[1] / (k + c0)); Z2 = (R2[0] / (k + c1), R2[1] / (k + c0))
                if safe(C, Z1, Z2):
                    st["leaves"].append((w0, w1, c0, c1, k, thin(C, Z1, Z2), zp)); return
    if d >= MAXD: st["unc"].append((w0, w1, c0, c1)); return
    if (w1 - w0) >= (c1 - c0) * 4:
        m = (w0 + w1) / 2; prove(w0, m, c0, c1, d + 1); prove(m, w1, c0, c1, d + 1)
    else:
        m = (c0 + c1) / 2; prove(w0, w1, c0, m, d + 1); prove(w0, w1, m, c1, d + 1)
prove(F(0), F(1), cr[0], cr[1], 0)
L = st["leaves"]
print(case, "gate" if GATE else "all phases", "skipped", st["skipped"], "nodes", st["nodes"], "leaves", len(L),
      "max |C| after thinning", max((len(x[5]) for x in L), default=0), "UNCOVERED", len(st["unc"]), "time %.0fs" % (time.time() - t0), flush=True)
for b in st["unc"][:6]: print("   uncovered w [%s, %s] c [%s, %s]" % b)
import json
json.dump([[str(x) for x in l[:4]] + [l[4], [str(n) for n in l[5]], str(l[6])] for l in L], open("k_phase_order8_v5_%s%s.json" % (case, "_gate" if GATE else ""), "w"))
