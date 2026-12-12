"""Order 5 near the AP: speeds s0, s0+g1, ..., s0+g1+..+g4 with gaps g_i = 1 + e_i/1000, e_i in
{-1, 0, 1} (81 patterns). For every subject: word (setters named by speed rank among the subject's
readings, b < c < d; ties broken by list order), laps, landing t (absolute) and the AP instant u/5 it
is next to (u = 1..4, scale g = 1). Exact Fractions; cascade = order5_word_map_v1.cascade; landing
checked against the brute-force first lonely instant."""
import itertools, collections
from fractions import Fraction as F
from order5_word_map_v1 import cascade, first_lonely_R

E = F(1, 1000)
summary = collections.Counter()
rows = []
for es in itertools.product((-1, 0, 1), repeat=4):
    gaps = [1 + e * E for e in es]
    sp = [F(7)]
    for g in gaps:
        sp.append(sp[-1] + g)
    out = []
    for i in range(5):
        ds = sorted(abs(sp[j] - sp[i]) for j in range(5) if j != i)
        m = ds[0]
        b, c, d = ds[1] / m, ds[2] / m, ds[3] / m
        R, word = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
        assert first_lonely_R([F(1), b, c, d], R) == R
        t = R / (5 * m)
        w = "".join(n for n, k in word) or "-"
        laps = tuple(k for n, k in word)
        u = min(range(1, 5), key=lambda u: abs(t - F(u, 5)))
        dist = abs(t - F(u, 5))
        tag = f"u={u}" if dist < F(1, 50) else "far"
        role = "end" if i in (0, 4) else "inner"
        summary[(role, w, laps, tag)] += 1
        out.append(f"{'ABCDE'[i]}:{w:5s}{str(laps):12s} t={float(t):.4f} {tag}")
    rows.append((es, out))
for es, out in rows:
    print(es, " | ".join(out))
print("\nsummary (role, word, laps, nearest AP instant): count")
for k, v in sorted(summary.items()):
    print(" ", k, v)
