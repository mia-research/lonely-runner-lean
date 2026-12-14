"""E1100: 2-SAT refutation certificates for the k-phase lemma (Lean-checkable form).
Per v5 leaf (anchor k, candidates n_a) and blocks of z-pieces B1 (reading y1) x B2 (reading y2):
 variables x_a = "y1 blocks a"; coverage "y1 or y2 blocks a" (else a is the witness);
 E1 pair (a, b) separated for y1 on B1  =>  not (x_a and x_b)            : x_a -> not x_b
 E2 pair (a, b) separated for y2 on B2  =>  not (not x_a and not x_b)    : not x_a -> x_b
 Unsatisfiable iff for some a there are implication paths x_a => not x_a and not x_a => x_a.
 The two paths form the certificate (alternating E1 / E2 edges).
Pieces have the leaf's own v5 width (1/32 or 1/128); blocks are grown greedily (first along y2, then along y1) while one certificate stays valid.
Separation over a block [z0, z1]: z|D| in [m + 1/4, m + 3/4] for all z in the block.  Exact Fractions.
Writes k_phase_twosat_v1_<CASE>.json; prints block counts and edge totals."""
from fractions import Fraction as F
from math import floor, ceil
from itertools import combinations
from collections import deque
import json, sys
Q = F(1, 4)
CASES = {"G6P": (2, (F(1), F(9, 4)), (F(2), F(13, 4))), "G6Q": (2, (F(3, 4), F(2)), (F(7, 4), F(3))),
         "G7P": (3, (F(3, 4), F(2)), (F(1), F(9, 4))), "G7Q": (3, (F(1), F(9, 4)), (F(3, 4), F(2))),
         "G8P": (4, (F(7, 4), F(3)), (F(3, 4), F(2))), "G8Q": (4, (F(2), F(13, 4)), (F(1), F(9, 4)))}
def sep(D, z0, z1):
    D = abs(D); a, b = z0 * D, z1 * D; m = floor(a - Q)
    return a >= m + Q and b <= m + 1 - Q
def edges(ns, z0, z1): return {(a, b) for a, b in combinations(range(len(ns)), 2) if sep(ns[a] - ns[b], z0, z1)}
def refute(q, E1, E2):
    # literal (a, True) = x_a, (a, False) = not x_a
    adj = {(a, s): [] for a in range(q) for s in (True, False)}
    for a, b in E1: adj[(a, True)].append(((b, False), ("E1", a, b))); adj[(b, True)].append(((a, False), ("E1", a, b)))
    for a, b in E2: adj[(a, False)].append(((b, True), ("E2", a, b))); adj[(b, False)].append(((a, True), ("E2", a, b)))
    def path(src, dst):
        prev = {src: None}; dq = deque([src])
        while dq:
            v = dq.popleft()
            if v == dst: break
            for u, e in adj[v]:
                if u not in prev: prev[u] = (v, e); dq.append(u)
        if dst not in prev: return None
        out = []; v = dst
        while prev[v]: v0, e = prev[v]; out.append((v0, v, e)); v = v0
        return out[::-1]
    best = None
    for a in range(q):
        p1 = path((a, True), (a, False))
        if p1 is None: continue
        p2 = path((a, False), (a, True))
        if p2 is None: continue
        if best is None or len(p1) + len(p2) < len(best[1]) + len(best[2]): best = (a, p1, p2)
    return best
case = sys.argv[1]; k0, R1, R2 = CASES[case]
leaves = json.load(open("k_phase_order8_v5_%s_gate.json" % case))
out = []; nblocks = 0; nedges = 0
for lf in leaves:
    w0, w1, c0, c1 = map(F, lf[:4]); k = lf[4]; ns = [F(x) for x in lf[5]]; q = len(ns)
    ZP = F(lf[6])   # the leaf's own z-piece width from v5
    Z1 = (R1[0] / (k + c1), R1[1] / (k + c0)); Z2 = (R2[0] / (k + c1), R2[1] / (k + c0))
    I1 = list(range(floor(Z1[0] / ZP), ceil(Z1[1] / ZP))); I2 = list(range(floor(Z2[0] / ZP), ceil(Z2[1] / ZP)))
    blocks = []
    i = 0
    while i < len(I1):
        # grow along y1 as far as a full-y2 cover with the same block boundaries stays possible: simple approach:
        # for this y1 start, take the longest y1 run [i, i2] such that every y2 piece is coverable
        def cover_y2(i_lo, i_hi):
            z10, z11 = I1[i_lo] * ZP, (I1[i_hi] + 1) * ZP
            E1 = edges(ns, z10, z11); res = []; j = 0
            while j < len(I2):
                j2 = j; cert = None
                while j2 < len(I2):
                    c = refute(q, E1, edges(ns, I2[j] * ZP, (I2[j2] + 1) * ZP))
                    if c is None: break
                    cert = (j2, c); j2 += 1
                if cert is None: return None
                res.append(((z10, z11), (I2[j] * ZP, (I2[cert[0]] + 1) * ZP), cert[1])); j = cert[0] + 1
            return res
        best = cover_y2(i, i); assert best is not None, ("piece fails", lf, I1[i])
        i2 = i
        while i2 + 1 < len(I1):
            r = cover_y2(i, i2 + 1)
            if r is None or len(r) > len(best) + 2: break
            best = r; i2 += 1
        blocks += best; i = i2 + 1
    nblocks += len(blocks); nedges += sum(len(c[1]) + len(c[2]) for _, _, c in blocks)
    out.append({"rect": lf[:4], "k": k, "ns": lf[5],
                "blocks": [[[str(x) for x in b1], [str(x) for x in b2], c[0],
                            [[e[0], e[1], e[2]] for _, _, e in c[1]], [[e[0], e[1], e[2]] for _, _, e in c[2]]] for b1, b2, c in blocks]})
json.dump(out, open("k_phase_twosat_v1_%s.json" % case, "w"))
print(case, "leaves", len(out), "blocks", nblocks, "edges used", nedges, flush=True)
