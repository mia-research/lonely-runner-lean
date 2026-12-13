"""Order six: how close is each arrangement to a phi(6) global-isolation arrangement at the
scale where each runner lands?  Search only.

Arrangement: six speeds v_0..v_5 (all positive; rule 1).  At time T the grid at scale
h = 1/(6T) is A + h*a_j with integers a_j in pairwise distinct classes mod 6 (any integer in
each class, any assignment of classes, any translation A).  Its offset in grid units is
  dg(T) = min over (A, a) of max_j |6 T v_j - A' - a_j|,
computed exactly per class assignment as half the shortest arc on a circle of length 6.
A runner's landing: order-six cascade on its readings |v_j - v_i| scaled by the smallest,
from R = 1 (t = 1/(6 d_min)), moving to the largest exit (6l+1)/q while some q blocks.
"""
import sys, itertools, random
from fractions import Fraction as F
import numpy as np

N = 6
PERMS = np.array(list(itertools.permutations(range(N))), dtype=float)

def dg(Ts, v):
    Ts = np.atleast_1d(np.asarray(Ts, float)); v = np.asarray(v, float)
    y = 6.0 * Ts[:, None] * v[None, :]                      # (nT, 6)
    z = np.mod(y[:, None, :] - PERMS[None, :, :], N)        # (nT, 720, 6)
    z.sort(axis=2)
    gaps = np.diff(z, axis=2)
    wrap = N - (z[:, :, -1] - z[:, :, 0])
    mg = np.maximum(gaps.max(axis=2), wrap)
    return ((N - mg) / 2).min(axis=1)

def landing(readings):
    r = sorted(readings); m = r[0]; q = [x / m for x in r]
    R = F(1)
    for _ in range(400):
        bl = []
        for x in q:
            l = round(x * R / 6)
            if abs(x * R - 6 * l) < 1: bl.append((6 * l + 1) / x)
        if not bl: return R, m
        R = max(bl)
    return None, m

def runner_landings(v):
    out = []
    for i in range(N):
        rd = [abs(v[j] - v[i]) for j in range(N) if j != i]
        R, m = landing(rd)
        out.append((R, m))
    return out

def analyse(name, v, rng, nbase=400, nscan=1500):
    v = [F(x) for x in v]; vf = [float(x) for x in v]
    L = runner_landings(v)
    rows = []
    ts = [float(R / (6 * m)) for R, m in L if R is not None]
    lo, hi = min(ts) / 2, max(ts) * 2
    base = dg(np.exp(rng.uniform(np.log(lo), np.log(hi), nbase)), vf)
    for i, (R, m) in enumerate(L):
        if R is None: rows.append((i, None)); continue
        t = float(R / (6 * m)); d0 = float(dg([t], vf)[0])
        pct = float((base <= d0 + 1e-12).mean())
        Rs = np.linspace(max(float(R) - 1, 0.5), float(R) + 1, nscan)
        dd = dg(Rs / (6 * float(m)), vf); k = int(dd.argmin())
        rows.append((i, float(R), d0, pct, float(dd[k]), float(Rs[k] - float(R))))
    return rows, base

def fmt(rows):
    s = []
    for r in rows:
        if r[1] is None: s.append(f"  runner {r[0]}: no landing within 400 moves"); continue
        i, R, d0, pct, dmin, dR = r
        s.append(f"  runner {i}: lands R={R:.4f}  dg(landing)={d0:.3f}  share of base times with dg<=that: {pct:.3f}"
                 f"  min dg within R+-1: {dmin:.3f} at dR={dR:+.3f}")
    return "\n".join(s)

if __name__ == "__main__":
    rng = np.random.default_rng(20261213); prng = random.Random(20261213)
    summary = {}
    def run(group, name, v):
        rows, base = analyse(name, v, rng)
        print(f"{group} {name} speeds={[str(x) for x in v]}  base dg median {np.median(base):.3f}")
        print(fmt(rows))
        summary.setdefault(group, []).extend([r for r in rows if r[1] is not None])
    # E: the owner's example, subject slowest
    run("E", "1,2,3,4,8", [F(10), F(11), F(12), F(13), F(14), F(18)])
    run("E", "1,2,3,4,10", [F(10), F(11), F(12), F(13), F(14), F(20)])
    # C: residue-distinct integer grids plus offsets of sigma grid units (control: dg small by construction)
    for sigma in (F(1, 50), F(1, 10), F(3, 10)):
        for k in range(10):
            cls = list(range(6)); prng.shuffle(cls)
            a = sorted(6 * prng.randint(0, 6) + c for c in cls)
            a = [x + 6 * j for j, x in enumerate(a)]  # distinct, increasing, classes kept
            v = [F(x) + sigma * F(prng.randint(-1000, 1000), 1000) + 50 for x in a]
            run(f"C{sigma}", f"#{k}", v)
    # X: the 35 order-six exceptions (subject readings 1,b,c,d; e is not fixed by them, so three
    # choices e = 8d/7, 8d/5, 3d), two sign patterns each
    ex = [l.split() for l in open("../colleague/exceptions35.txt") if l.strip() and not l.startswith("#")]
    pats = [(1, 1, 1, 1, 1), (1, -1, 1, -1, 1)]
    for row in ex:
      b_, c_, d_ = (F(x) for x in row[1:4])
      for ef in (F(8, 7), F(8, 5), F(3)):
        rd = [F(1), b_, c_, d_, ef * d_]
        for p in pats:
            v = [F(0)] + [s * x for s, x in zip(p, rd)]
            sh = 1 - min(v); v = [x + sh + 1 for x in v]
            run("X", f"{row[0]} b={float(b_):.4f} e={ef}d signs {p}", v)
    # Rnd: random rational arrangements
    for k in range(60):
        v = sorted(set(F(prng.randint(1000, 20000), 1000) for _ in range(6)))
        if len(v) == 6: run("Rnd", f"#{k}", v)
    print("\n== SUMMARY: dg at landings (grid units; 0 = on a phi(6) grid), and the share of base times at or below it")
    for g, rs in summary.items():
        d = np.array([r[2] for r in rs]); p = np.array([r[3] for r in rs]); m = np.array([r[4] for r in rs])
        print(f"{g:>8}: landings {len(rs)}  dg(landing) min {d.min():.3f} median {np.median(d):.3f} max {d.max():.3f}"
              f"  | share median {np.median(p):.3f}  | min dg within R+-1: median {np.median(m):.3f} max {m.max():.3f}")
