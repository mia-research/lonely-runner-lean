"""Order 4 near the AP: speeds s0, s0+g1, s0+g1+g2, s0+g1+g2+g3 with gaps 1+e_i. For every subject:
word, laps, landing t (absolute), and which AP unit instant (1/4 or 3/4, scale g=1) it is next to.
Exact Fractions; cascade = order4_word_map_v1.cascade on the subject's readings in units of d_min."""
import importlib.util, itertools
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location("wm", "order4_word_map_v1.py"); wm = importlib.util.module_from_spec(spec); spec.loader.exec_module(wm)
E = F(1, 1000)
rows = []
for es in itertools.product((-1, 0, 1), repeat=3):
    if es == (0, 0, 0):
        pass
    gaps = [1 + e * E for e in es]
    sp = [F(5)]
    for g in gaps: sp.append(sp[-1] + g)
    out = []
    for i in range(4):
        ds = sorted(abs(sp[j] - sp[i]) for j in range(4) if j != i)
        m = ds[0]
        r, s = ds[1] / m, ds[2] / m
        R, word = wm.cascade(r, s)
        fl = wm.first_lonely_R([F(1), r, s])
        assert R == fl
        t = R / (4 * m)
        w = "".join(n for n, k in word) or "-"
        near = "1/4" if abs(t - F(1, 4)) < F(1, 20) else ("3/4" if abs(t - F(3, 4)) < F(1, 20) else "other")
        out.append(f"{'abcd'[i]}:{w:3s} t={float(t):.4f}~{near}")
    rows.append((es, out))
for es, out in rows:
    print(es, " | ".join(out))
