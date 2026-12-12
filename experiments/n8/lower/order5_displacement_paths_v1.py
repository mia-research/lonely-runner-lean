"""Order 5: where the landing's isolation comes from, along a straight path from the AP.

Readings a = 1 <= b <= c <= d (units of d_min), R = 5 t. Lonely in the window R in [1, 4] means
R in [1, 4] minus the open in-way intervals ((5k-1)/x, (5k+1)/x), x in {b, c, d}, k >= 1 (the slowest
reading a = 1 is clear exactly on [1, 4] there). The lonely set in [1, 4] is a finite union of closed
components, each bounded by labelled endpoints: 1, 4, an exit (5k+1)/x or an entry (5k-1)/x.

Path: readings p(lam) = P0 + lam (P1 - P0), lam in [0, 1], from an AP P0 to the target P1 = (b, c, d).
  end AP   P0 = (2, 3, 4): the subject at one end, readings 1, 2, 3, 4;
  inner AP P0 = (1, 2, 3): the subject second, readings 1, 1, 2, 3;
  grid     P0 = the target's readings rounded to the nearest integers (integer speeds).
At the end AP the lonely set in [1, 4] is the points R = 1, 2, 3, 4 (the phi(5) instants); at the
inner AP and at a grid point it is computed exactly and its components are the starting origins
(printed u=point or u=(left, right)).
Every endpoint is m / (x0 + lam dx), so two endpoints meet at one exact rational lam. Between
consecutive such events the components and their endpoint labels are fixed. Components on adjacent
segments are linked when their closures meet at the event. Each component carries its ORIGIN: the AP
instants it continues (from lam = 0), or 'born@lam' if it first appears at an event lam > 0.
At lam = 1 the first component's left end is compared with the cascade landing (must be equal), and
its origin is reported. Exact Fractions throughout.
"""
from fractions import Fraction as F
import math, random, collections, sys
from order5_word_map_v1 import cascade
from order5_grammar_v1 import samples

N = 5
LO, HI = F(1), F(4)


def blocked(P, kmax):
    out = []
    for i, x in enumerate(P):
        for k in range(1, kmax[i] + 1):
            out.append(((F(N * k - 1) / x, (i, k, -1)), (F(N * k + 1) / x, (i, k, 1))))
    return out


def components(P, kmax):
    """Closed components of [1,4] minus the open blocked intervals; endpoints carry labels."""
    iv = sorted(blocked(P, kmax), key=lambda t: t[0][0])
    comps = []
    cur = (LO, "lo")
    for (l, ll), (r, rl) in iv:
        if r <= cur[0]:
            continue
        if l >= cur[0]:
            if l > HI:
                break
            comps.append((cur, (l, ll)))
        if r > cur[0]:
            cur = (r, rl)
        if cur[0] > HI:
            break
    if cur[0] <= HI:
        comps.append((cur, (HI, "hi")))
    return comps


def endpoint_value(label, P):
    if label == "lo":
        return LO
    if label == "hi":
        return HI
    i, k, sgn = label
    return F(N * k + sgn) / P[i]


def events(P0, P1, kmax):
    D = [P1[i] - P0[i] for i in range(3)]
    ends = [("lo", None), ("hi", None)]
    for i in range(3):
        for k in range(1, kmax[i] + 1):
            ends.append(((i, k, -1), None))
            ends.append(((i, k, 1), None))
    def num_den(lbl):  # value = m / (x0 + lam dx)  or constant
        if lbl in ("lo", "hi"):
            return None
        i, k, s = lbl
        return F(N * k + s), P0[i], D[i]
    ev = set()
    lbls = [e[0] for e in ends]
    nd = {l: num_den(l) for l in lbls}
    for a in range(len(lbls)):
        for b in range(a + 1, len(lbls)):
            A, B = nd[lbls[a]], nd[lbls[b]]
            if A is None and B is None:
                continue
            if A is None or B is None:
                c = LO if (lbls[a] if A is None else lbls[b]) == "lo" else HI
                m, x0, dx = A if A is not None else B
                if dx == 0:
                    continue
                lam = (m - c * x0) / (c * dx)
            else:
                (m1, x1, d1), (m2, x2, d2) = A, B
                den = m1 * d2 - m2 * d1
                if den == 0:
                    continue
                lam = (m2 * x1 - m1 * x2) / den
            if 0 < lam < 1:
                P = [P0[i] + lam * D[i] for i in range(3)]
                v = endpoint_value(lbls[a], P)
                if LO - 1 <= v <= HI + 1:
                    ev.add(lam)
    return sorted(ev)


def at(P0, P1, lam):
    return [P0[i] + lam * (P1[i] - P0[i]) for i in range(3)]


def closure_at(comp, P):
    (l, ll), (r, rl) = comp
    return endpoint_value(ll, P), endpoint_value(rl, P)


def track(P0, P1):
    kmax = [int(math.ceil((HI * max(P0[i], P1[i]) + 1) / N)) + 1 for i in range(3)]
    ev = events(P0, P1, kmax)
    pts = [F(0)] + ev + [F(1)]
    # lam = 0: AP lonely points
    ap = components(P0, kmax)
    prev = None
    prev_orig = None
    for s in range(len(pts) - 1):
        mid = (pts[s] + pts[s + 1]) / 2
        Pm = at(P0, P1, mid)
        comps = components(Pm, kmax)
        Pe = at(P0, P1, pts[s])
        orig = []
        for cpt in comps:
            l, r = closure_at(cpt, Pe)
            o = set()
            if s == 0:
                for (al, _), (ar, _) in ap:
                    if al <= r and l <= ar:
                        o.add(("u", al if al == ar else (al, ar)))
            else:
                for j, q in enumerate(prev):
                    ql, qr = closure_at(q, Pe)
                    if ql <= r and l <= qr:
                        o |= prev_orig[j]
            if not o:
                o = {("born", (pts[s], lab(cpt)))}
            orig.append(o)
        prev, prev_orig = comps, orig
    # lam = 1 itself
    comps1 = components(list(P1), kmax)
    orig1 = []
    for cpt in comps1:
        l, r = closure_at(cpt, list(P1))
        o = set()
        for j, q in enumerate(prev):
            ql, qr = closure_at(q, list(P1))
            if ql <= r and l <= qr:
                o |= prev_orig[j]
        if not o:
            o = {("born", (F(1), lab(cpt)))}
        orig1.append(o)
    return comps1, orig1, len(ev)


NAMES = "bcd"


def lab1(l):
    if l in ("lo", "hi"):
        return l
    i, k, sg = l
    return f"{NAMES[i]}{k}{'+' if sg > 0 else '-'}"


def lab(cpt):
    return lab1(cpt[0][1]) + "|" + lab1(cpt[1][1])


def fmt(o, short=False):
    out = []
    for t, v in sorted(o, key=lambda z: (z[0], str(z[1]))):
        if t == "u":
            out.append(f"u={v}")
        else:
            out.append("born" if short else f"born@{float(v[0]):.4f}[{v[1]}]")
    return "{" + ",".join(out) + "}"


def pick(per_word, seed):
    random.seed(seed)
    by = collections.defaultdict(list)
    for t in samples():
        R, word = cascade([("a", F(1)), ("b", t[0]), ("c", t[1]), ("d", t[2])])
        by["".join(x for x, k in word) or "-"].append((t, R, word))
    out = []
    for w in sorted(by):
        L = by[w]
        random.shuffle(L)
        out.extend((w, *z) for z in L[:per_word])
    return out


def main():
    per_word = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    picks = pick(per_word, 8)
    table = collections.Counter()
    mism = 0
    for name, P0g in (("end", [F(2), F(3), F(4)]), ("inner", [F(1), F(2), F(3)]), ("grid", None)):
        for w, t, Rstar, word in picks:
            P0 = P0g if P0g is not None else [F(max(1, round(x))) for x in t]
            comps, orig, nev = track(P0, list(t))
            first = comps[0]
            if first[0][0] != Rstar:
                mism += 1
                print("MISMATCH", name, w, t, first, Rstar)
                continue
            key = fmt(orig[0], short=True)
            table[(name, w, key)] += 1
            allc = "  ".join(f"{float(c[0][0]):.4f}:{lab(c)}:{fmt(o)}" for c, o in zip(comps, orig))
            print(f"{name:5s} {w:10s} b={str(t[0]):>12s} c={str(t[1]):>12s} d={str(t[2]):>12s} "
                  f"R*={float(Rstar):.5f} events={nev:5d} first {fmt(orig[0])} | all: {allc}")
    print(f"paths: {3 * len(picks)}; first component left end != cascade landing: {mism}")
    print("summary (path, word, origin of the landing's component): count")
    for (n, w, k), c in sorted(table.items()):
        print(f"  {n:5s} {w:10s} {k:30s} {c}")


if __name__ == "__main__":
    main()
