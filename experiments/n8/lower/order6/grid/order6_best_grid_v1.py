"""Order six: for each arrangement of six speeds, the closest phi(6) global-isolation arrangement
over ALL scales and ALL class choices (owner, 2026-12-13: speed 1 may be 1, 7, 13, ...; the step
may be any real).  Search only, floating point.

At time T the grid has step h = 1/(6T) (isolation instant T = 1/(6h)).  Offset in steps:
  dg(T) = min over translation A' and integers a_j pairwise distinct mod 6 of max_j |6 T v_j - A' - a_j|.
Fast form used for the scan (equal to dg when dg < 1/2): an arc of length below 1 holding the
fractional parts of y_j = 6 T v_j leaves out part of one gap; for each of the six gaps take the
shortest such arc, round about its centre, keep it if the six classes mod 6 are distinct; dg is
the least kept half-length, else dg >= 1/2 (recorded as 0.5).  Cross-checked against the exact 720-assignment
form (order6_grid_proximity_v1.dg) on random times.
R = 6 T d_min, d_min = the smallest difference between two speeds; R = 1 is the cascade start,
where the two closest speeds are exactly one step apart.
"""
import math, random
import numpy as np
from order6_grid_proximity_v1 import dg as dg_exact

def dg_fast(Ts, v):
    v = np.asarray(v, float); Ts = np.asarray(Ts, float)
    y = 6.0 * Ts[:, None] * v[None, :]
    f = np.mod(y, 1.0); o = np.argsort(f, axis=1); fs = np.take_along_axis(f, o, axis=1)
    nxt = np.concatenate([fs[:, 1:], fs[:, :1] + 1.0], axis=1)       # cut after point k: gap fs[k] -> nxt[k]
    res = np.full(len(Ts), 0.5)
    for k in range(6):
        gap = nxt[:, k] - fs[:, k]; half = (1.0 - gap) / 2
        A = nxt[:, k] + half                                             # arc runs from nxt[k] to fs[k] + 1
        a = np.round(y - A[:, None]).astype(np.int64) % 6
        a.sort(axis=1)
        ok = (np.diff(a, axis=1) > 0).all(axis=1) & (half < 0.5)
        res = np.where(ok & (half < res), half, res)
    return res

def best(v, Rmaxes=(10, 100, 1000), res=0.01):
    v = sorted(v); dmin = min(b - a for a, b in zip(v, v[1:])); vmax = max(abs(x) for x in v)
    out = []; R0 = 1.0; bestd, bestR = 0.5, None
    for Rm in Rmaxes:
        step = res * dmin / vmax
        for lo in np.arange(R0, Rm, 2e5 * step):
            Rs = np.arange(lo, min(lo + 2e5 * step, Rm), step)
            d = dg_fast(Rs / (6 * dmin), v); i = int(d.argmin())
            if d[i] < bestd: bestd, bestR = float(d[i]), float(Rs[i])
        out.append((Rm, bestd, bestR)); R0 = Rm
    return dmin, out

def fmt(name, v, dmin, out):
    s = " | ".join(f"R<={Rm}: {d:.3f}" + (f" at R={R:.3f}" if R else "") for Rm, d, R in out)
    return f"{name:<34} d_min={dmin:.4g}  best dg {s}"

if __name__ == "__main__":
    rng = np.random.default_rng(1213); pr = random.Random(1213)
    # cross-check fast vs exact
    worst = 0.0; agree = 0; tot = 0
    for _ in range(200):
        v = sorted(pr.uniform(1, 20) for _ in range(6)); Ts = rng.uniform(0.01, 5, 50)
        a, b = dg_fast(Ts, v), dg_exact(Ts, v)
        m = b < 0.5 - 1e-9; tot += m.sum(); agree += (np.abs(a[m] - b[m]) < 1e-9).sum()
        worst = max(worst, float(np.abs(np.minimum(a, 0.5) - np.minimum(b, 0.5)).max()))
    print(f"CROSS-CHECK: times with exact dg < 1/2: {tot}; fast form equal there (1e-9): {agree};"
          f" max |fast - exact| after capping at 1/2: {worst:.2e}")
    groups = {}
    def run(g, name, v):
        dmin, out = best(v); groups.setdefault(g, []).append(out); print(g, fmt(name, v, dmin, out), flush=True)
    run("U", "1, 1.1, 3, 4, 5, 6", [1, 1.1, 3, 4, 5, 6])
    run("U", "1, 2, 3, 4, 8, 12 (integers)", [1, 2, 3, 4, 8, 12])
    run("U", "1, 2, 3, 4, 5, 12 (phi(6) grid)", [1, 2, 3, 4, 5, 12])
    for k in range(10):
        cls = list(range(6)); pr.shuffle(cls); a = sorted(6 * pr.randint(0, 5) + c for c in cls)
        a = [x + 6 * j for j, x in enumerate(a)]
        run("G", f"grid+1/10 #{k}", [x + 0.1 * pr.uniform(-1, 1) + 10 for x in a])
    for k in range(30):
        while True:
            v = sorted(set(pr.randint(1, 30) for _ in range(6)))
            if len(v) == 6: break
        run("I", f"integers {v}", v)
    for k in range(30):
        run("Irr", f"irrational #{k}", sorted(pr.uniform(1, 20) + math.sqrt(2) * pr.randint(1, 9) for _ in range(6)))
    ex = [l.split() for l in open("../colleague/exceptions35.txt") if l.strip() and not l.startswith("#")]
    for row in ex:
        b, c, d = (float(eval(x)) for x in row[1:4])
        run("X", f"{row[0]} b={b:.3f}", [10, 11, 10 + b, 10 + c, 10 + d, 10 + 1.6 * d])
    print("\n== SUMMARY: best dg over all scales with R in [1, Rmax] (steps; 0 = on a phi(6) grid; 0.5 = none below 1/2)")
    for g, rows in groups.items():
        for j, Rm in enumerate((10, 100, 1000)):
            d = np.array([r[j][1] for r in rows])
            print(f"{g:>4} R<={Rm:<5} n={len(d):<3} min {d.min():.3f}  median {np.median(d):.3f}  max {d.max():.3f}"
                  f"  share below 0.1: {(d < 0.1).mean():.2f}  below 0.25: {(d < 0.25).mean():.2f}")
