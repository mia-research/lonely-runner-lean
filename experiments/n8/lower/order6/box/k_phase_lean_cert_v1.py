"""E1100: the Lean-level certificate for the k-phase lemma, built from the v5 leaves (k_phase_order8_v5_*.json).
Per leaf (rectangle, anchor k, candidates n_a) and per extra reading y with z = y/(k+c) in [Zlo, Zhi]:
 * u = wy - z w reduced mod 1 (u' in [0,1)); the phase of y at tau_a is u' + z n_a (up to an integer).
 * z is cut into pieces of width zp; in each piece the u'-circle is cut at the endpoints of the arcs
   (-1/8 - z1 n_a, 1/8 - z0 n_a) mod 1 into closed elementary intervals [e_r, e_{r+1}].
 * On [e_r, e_{r+1}] x piece, candidate a is SAFE if some integer m has m + 1/8 <= e_r + z0 n_a and
   e_{r+1} + z1 n_a <= m + 7/8 (then u' + z n_a is clear); K_r = the candidates that are not safe.
 * Combination: for every K1 (reading y1) and K2 (reading y2): K1 u K2 != all candidates.
The coarsest uniform zp in (1/8, 1/16, 1/32, 1/64, 1/128) that passes is used.  Reports the Lean leaf-fact
count (number of SAFE (a, r, piece) facts) per case.  Exact Fractions.  Writes k_phase_lean_cert_v1_<CASE>.json."""
from fractions import Fraction as F
from math import floor, ceil
import json, sys
R = F(1, 8)
CASES = {"G6P": (2, (F(1), F(9, 4)), (F(2), F(13, 4))), "G6Q": (2, (F(3, 4), F(2)), (F(7, 4), F(3))),
         "G7P": (3, (F(3, 4), F(2)), (F(1), F(9, 4))), "G7Q": (3, (F(1), F(9, 4)), (F(3, 4), F(2))),
         "G8P": (4, (F(7, 4), F(3)), (F(3, 4), F(2))), "G8Q": (4, (F(2), F(13, 4)), (F(1), F(9, 4)))}
def reading_cert(ns, zlo, zhi, zp):
    out = []   # list of (z0, z1, [(e0, e1, Kmask, [(a, m)])])
    for i in range(floor(zlo / zp), ceil(zhi / zp)):
        z0, z1 = i * zp, (i + 1) * zp
        es = {F(0), F(1)}
        for n in ns:
            for x in (-R - z1 * n, R - z0 * n): es.add(x - floor(x))
        es = sorted(es); ivs = []
        for e0, e1 in zip(es, es[1:]):
            K = 0; safe = []
            for a, n in enumerate(ns):
                lo, hi = e0 + z0 * n, e1 + z1 * n
                m = floor(lo - R)
                if lo >= m + R and hi <= m + 1 - R: safe.append((a, m))
                else: K |= 1 << a
            ivs.append((e0, e1, K, safe))
        out.append((z0, z1, ivs))
    return out
def masks(cert): return {K for _, _, ivs in cert for _, _, K, _ in ivs}
case = sys.argv[1]
k0, R1, R2 = CASES[case]
leaves = json.load(open("k_phase_order8_v5_%s_gate.json" % case))
total = 0; out = []
for lf in leaves:
    w0, w1, c0, c1 = map(F, lf[:4]); k = lf[4]; ns = [F(x) for x in lf[5]]
    full = (1 << len(ns)) - 1
    Z1 = (R1[0] / (k + c1), R1[1] / (k + c0)); Z2 = (R2[0] / (k + c1), R2[1] / (k + c0))
    done = None
    for zp in (F(1, 8), F(1, 16), F(1, 32), F(1, 64), F(1, 128)):
        c1c = reading_cert(ns, *Z1, zp); c2c = reading_cert(ns, *Z2, zp)
        M1, M2 = masks(c1c), masks(c2c)
        if all((a | b) != full for a in M1 for b in M2):
            done = (zp, c1c, c2c, sorted(M1), sorted(M2)); break
    assert done, ("leaf fails", lf)
    zp, c1c, c2c, M1, M2 = done
    facts = sum(len(s) for cc in (c1c, c2c) for _, _, ivs in cc for _, _, _, s in ivs)
    total += facts
    out.append({"rect": lf[:4], "k": k, "ns": lf[5], "zp": str(zp), "M1": M1, "M2": M2,
                "c1": [[str(z0), str(z1), [[str(e0), str(e1), K, [[a, m] for a, m in s]] for e0, e1, K, s in ivs]] for z0, z1, ivs in c1c],
                "c2": [[str(z0), str(z1), [[str(e0), str(e1), K, [[a, m] for a, m in s]] for e0, e1, K, s in ivs]] for z0, z1, ivs in c2c]})
json.dump(out, open("k_phase_lean_cert_v1_%s.json" % case, "w"))
zps = {}
for o in out: zps[o["zp"]] = zps.get(o["zp"], 0) + 1
print(case, "leaves", len(out), "z-piece widths", zps, "SAFE facts", total, "max family sizes", max(len(o["M1"]) for o in out), max(len(o["M2"]) for o in out))
