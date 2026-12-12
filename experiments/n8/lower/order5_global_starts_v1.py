"""Order 5: paths from the nearest phi(5) global isolation, not only the AP.

Owner, chat 2026-12-12: "Its not just AP, its any global isolation which is phi(n)".
A global-isolation start: integer speeds distinct mod 5. Then at every t = u/5 (u a unit mod 5,
plus whole laps) every pair is at distance >= 1/5. With the subject at one end, speeds
s, s+A, s+B, s+C, s+D (integers, A <= B <= C <= D, A the nearest), the condition is that
0, A, B, C, D are distinct mod 5. In the subject's units (nearest reading 1) the start readings are
1, B/A, C/A, D/A, R = 5 d_min t, and the global instants are R = A (u + 5 j).

Lonely set tracked on [1, HI] with HI = 4A (so it holds the global instants u = 1..4 of the first
lap): R minus the open in-way windows ((5k-1)/x, (5k+1)/x) of every reading, the nearest (x = 1)
included. Components, events and links as in order5_displacement_paths_v1 (exact rational event
lam where two endpoints meet). For each target (same 334 targets, at most 8 per word) and each scale
A = 1..AMAX, the start is the global-isolation point at that scale nearest in max-norm on the
readings, among PRIMITIVE starts (gcd(A, B, C, D) = 1). Readings are differences in units of the
nearest gap and R = 5 d_min t, so speeds g (s, s+A, ...) for any g > 0, and any common offset, give
the same readings and the same lonely set (owner, chat 2026-12-12: "1...5, 0.00001...0.00005 and
1M...8M are the same thing"); a start with a common factor g is the start at scale A/g, already
counted. Reported per target and scale: whether the landing's component continues a start
component that contains a global instant, continues a start component without one, or is born on
the path. Exact Fractions throughout.
"""
from fractions import Fraction as F
import math, collections, sys
from order5_displacement_paths_v1 import pick

N = 5
AMAX = 4
LO = F(1)


def endpoints_labels(P, kmax):
    labs = []
    for i in range(len(P)):
        for k in range(1, kmax[i] + 1):
            labs.append((i, k, -1))
            labs.append((i, k, 1))
    return labs


def val(lbl, P, HI):
    if lbl == "lo":
        return LO
    if lbl == "hi":
        return HI
    i, k, s = lbl
    return F(N * k + s) / P[i]


def components(P, kmax, HI):
    iv = []
    for i, x in enumerate(P):
        for k in range(1, kmax[i] + 1):
            iv.append(((F(N * k - 1) / x, (i, k, -1)), (F(N * k + 1) / x, (i, k, 1))))
    iv.sort(key=lambda t: t[0][0])
    comps, cur = [], (LO, "lo")
    for (l, ll), (r, rl) in iv:
        if r <= cur[0]:
            continue
        if l >= cur[0]:
            if l > HI:
                break
            comps.append((cur, (l, ll)))
        cur = (r, rl)
        if cur[0] > HI:
            break
    if cur[0] <= HI:
        comps.append((cur, (HI, "hi")))
    return comps


def events(P0, P1, kmax, HI):
    D = [P1[i] - P0[i] for i in range(len(P0))]
    labs = endpoints_labels(P0, kmax)
    ev = set()
    fn = [(F(N * k + s), P0[i], D[i]) for (i, k, s) in labs]
    for a in range(len(labs)):
        m1, x1, d1 = fn[a]
        for cst in (LO, HI):
            if d1 != 0:
                lam = (m1 - cst * x1) / (cst * d1)
                if 0 < lam < 1:
                    ev.add(lam)
        for b in range(a + 1, len(labs)):
            m2, x2, d2 = fn[b]
            den = m1 * d2 - m2 * d1
            if den == 0:
                continue
            lam = (m2 * x1 - m1 * x2) / den
            if 0 < lam < 1:
                v = m1 / (x1 + lam * d1)
                if LO <= v <= HI:
                    ev.add(lam)
    return sorted(ev)


def track(P0, P1, HI):
    kmax = [int(math.ceil((HI * max(P0[i], P1[i]) + 1) / N)) + 1 for i in range(len(P0))]
    at = lambda lam: [P0[i] + lam * (P1[i] - P0[i]) for i in range(len(P0))]
    clo = lambda c, P: (val(c[0][1], P, HI), val(c[1][1], P, HI))
    ev = events(P0, P1, kmax, HI)
    pts = [F(0)] + ev + [F(1)]
    start = components(P0, kmax, HI)
    prev = prev_o = None
    for s in range(len(pts) - 1):
        comps = components(at((pts[s] + pts[s + 1]) / 2), kmax, HI)
        Pe = at(pts[s])
        orig = []
        for c in comps:
            l, r = clo(c, Pe)
            o = set()
            if s == 0:
                for j, q in enumerate(start):
                    ql, qr = q[0][0], q[1][0]
                    if ql <= r and l <= qr:
                        o.add(("s", j))
            else:
                for j, q in enumerate(prev):
                    ql, qr = clo(q, Pe)
                    if ql <= r and l <= qr:
                        o |= prev_o[j]
            orig.append(o or {("born", pts[s])})
        prev, prev_o = comps, orig
    P1 = list(P1)
    comps1 = components(P1, kmax, HI)
    orig1 = []
    for c in comps1:
        l, r = clo(c, P1)
        o = set()
        for j, q in enumerate(prev):
            ql, qr = clo(q, P1)
            if ql <= r and l <= qr:
                o |= prev_o[j]
        orig1.append(o or {("born", F(1))})
    return start, comps1, orig1, len(ev)


def nearest_global(t, A):
    best = None
    rng = [range(max(A, math.floor(x * A) - 3), math.ceil(x * A) + 4) for x in t]
    for B in rng[0]:
        for C in rng[1]:
            if C < B:
                continue
            for D in rng[2]:
                if D < C or len({0, A % 5, B % 5, C % 5, D % 5}) != 5:
                    continue
                if math.gcd(math.gcd(A, B), math.gcd(C, D)) != 1:
                    continue  # a common factor g is the same start as the one at scale A/g
                P = [F(B, A), F(C, A), F(D, A)]
                dist = max(abs(x - y) for x, y in zip(t, P))
                if best is None or dist < best[0]:
                    best = (dist, P)
    return best


def main():
    per_word = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    picks = pick(per_word, 8)
    tally = collections.Counter()
    best_any = collections.Counter()
    stally = collections.Counter()
    mism = 0
    for w, t, Rstar, word in picks:
        t = list(t)
        res = {}
        survived = {}
        for A in range(1, AMAX + 1):
            dist, P0 = nearest_global(t, A)
            HI = F(4 * A)
            gi = [F(A * u) for u in (1, 2, 3, 4)]
            start, comps, orig, nev = track([F(1)] + P0, [F(1)] + t, HI)
            if comps[0][0][0] != Rstar:
                mism += 1
                print("MISMATCH", w, t, A)
                continue
            o = orig[0]
            if all(z[0] == "s" for z in o):
                hit = sorted({g for z in o for g in gi
                              if start[z[1]][0][0] <= g <= start[z[1]][1][0]})
                kind = f"global {[str(g) for g in hit]}" if hit else "start, no global instant"
                cls = "global" if hit else "start"
            else:
                kind, cls = "born", "born"
            gstart = {j for j, q in enumerate(start) if any(q[0][0] <= g <= q[1][0] for g in gi)}
            surv = [c[0][0] for c, oo in zip(comps, orig)
                    if any(z[0] == "s" and z[1] in gstart for z in oo)]
            res[A] = cls
            survived[A] = bool(surv)
            tally[(A, cls)] += 1
            stally[(A, bool(surv))] += 1
            print(f"{w:10s} A={A} start {[str(x) for x in P0]} dist={float(dist):.4f} "
                  f"R*={float(Rstar):.5f} events={nev} landing component: {kind}; "
                  f"global-instant components surviving at target: "
                  f"{[f'{float(x):.4f}' for x in surv]}")
        best_any["landing continues a global instant at some scale <= %d" % AMAX
                 if "global" in res.values() else
                 "landing continues a global instant at no scale <= %d" % AMAX] += 1
        best_any["a global instant survives at some scale <= %d" % AMAX
                 if any(survived.values()) else
                 "a global instant survives at no scale <= %d" % AMAX] += 1
        if not any(survived.values()):
            print(f"  NO SURVIVOR {w} {[str(x) for x in t]}")
    print(f"targets: {len(picks)}; first component left end != cascade landing: {mism}")
    for (A, c), v in sorted(tally.items()):
        print(f"  A={A}  {c}: {v}")
    for (A, b), v in sorted(stally.items()):
        print(f"  A={A}  a global-instant component survives at the target: {b}: {v}")
    for k, v in sorted(best_any.items()):
        print(f"  {k}: {v}")


if __name__ == "__main__":
    main()
