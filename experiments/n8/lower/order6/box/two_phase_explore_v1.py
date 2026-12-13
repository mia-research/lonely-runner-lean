"""Exploration (floating point, indicative only) for E1096: two-phase per-lap lemma.
Readings: core w + (k + c) tau, k in K (five consecutive integers), and third w_y + y tau.
T1(c, y) = max over phases (w, w_y) of the first tau >= 0 at which all are clear at 1/8."""
import math
R = 1 / 8
def first_tau(rs, ws, cap=4.0):
    cands = sorted({(j + R - w) / r for r, w in zip(rs, ws) for j in range(-1, int(cap * r) + 2) if (j + R - w) / r >= 0} | {0.0})
    for t in cands:
        if t > cap: return None
        ok = True
        for r, w in zip(rs, ws):
            f = (w + r * t + 1e-12) % 1
            if not (R - 1e-9 <= f <= 1 - R + 1e-9): ok = False; break
        if ok: return t
    return None
G = 24
for name, K, crange, yrange in [("line0 P", range(2, 7), (-0.25, 0), (1, 2.25)), ("line0 Q", range(2, 7), (0, 0.25), (0.75, 2)),
                                ("line1 P", range(3, 8), (-0.25, 0), (0.75, 2)), ("line1 Q", range(3, 8), (0, 0.25), (1, 2.25))]:
    worst = (0, None); never = []
    for ci in range(3):
        c = crange[0] + (crange[1] - crange[0]) * ci / 2
        for yi in range(11):
            y = yrange[0] + (yrange[1] - yrange[0]) * yi / 10
            for a in range(G):
                for b in range(G):
                    w, wy = a / G, b / G
                    rs = [k + c for k in K] + [y]; ws = [w] * len(K) + [wy]
                    t = first_tau(rs, ws)
                    if t is None: never.append((c, y, w, wy))
                    elif t > worst[0]: worst = (t, (c, y, w, wy))
    print(f"{name}: worst first tau {worst[0]:.3f} at (c, y, w, wy) = {tuple(round(x, 3) for x in worst[1])}; phase pairs never clear by tau = 4: {len(never)}")
    if never: print("   e.g.", [tuple(round(x, 3) for x in v) for v in never[:5]])
