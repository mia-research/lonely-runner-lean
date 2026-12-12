"""Order 4: the closed-form word regions against the cascade, exact Fractions.

Readings 1 <= r <= s (units of d_min), R = 4*d_min*t. Blocked set B = union over k >= 1 of
(4k-1, 4k+1); lap kappa(x) = the k with x in (4k-1, 4k+1). Rule (derived in ORDER4_DISPLACEMENT_v2 §3):

  start:   W0 = {x in {r, s} : x in B}
  "-"      if W0 empty.
  first setter F: the element of W0 with the larger exit (4*kappa(x)+1)/x (ties: both at once).
  F = s, lap a:  u = (4a+1) r / s  (r's coordinate in s's view)
                 u not in B           -> "s",   place R = (4a+1)/s
                 else b = kappa(u), w = (4b+1) s / r
                      w not in B      -> "sr",  place R = (4b+1)/r
                      else c = kappa(w)-> "srs", place R = (4c+1)/s
  F = r, lap b:  v = (4b+1) s / r  (s's coordinate in r's view)
                 v not in B           -> "r",   place R = (4b+1)/r
                 else c = kappa(v)    -> "rs",  place R = (4c+1)/s

Compared with the D3 cascade (order4_word_map_v1.cascade): word and landing.
"""
import importlib.util, random, math
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location("wm", "order4_word_map_v1.py")
wm = importlib.util.module_from_spec(spec); spec.loader.exec_module(wm)


def kappa(x):
    k = round(x / 4)
    return k if abs(x - 4 * k) < 1 else None


def rule(r, s):
    W0 = [(n, x, kappa(x)) for n, x in (("r", r), ("s", s)) if kappa(x) is not None and kappa(x) >= 1]
    if not W0:
        return "-", F(1)
    exits = {n: F(4 * k + 1) / x for n, x, k in W0}
    if len(exits) == 2 and exits["r"] == exits["s"]:
        return "tie", exits["r"]
    first = max(exits, key=lambda n: exits[n])
    if first == "s":
        a = kappa(s)
        u = (4 * a + 1) * r / s
        b = kappa(u)
        if b is None:
            return "s", F(4 * a + 1) / s
        w = (4 * b + 1) * s / r
        c = kappa(w)
        if c is None:
            return "sr", F(4 * b + 1) / r
        return "srs", F(4 * c + 1) / s
    b = kappa(r)
    v = (4 * b + 1) * s / r
    c = kappa(v)
    if c is None:
        return "r", F(4 * b + 1) / r
    return "rs", F(4 * c + 1) / s


def main():
    random.seed(44)
    samples = set()
    for a in range(20, 241):
        for b in range(a, 241):
            samples.add((F(a, 20), F(b, 20)))
    for _ in range(30000):
        r = 1 + F(random.randint(0, 6000), random.randint(1, 97))
        s = r + F(random.randint(0, 6000), random.randint(1, 97))
        samples.add((r, s))
    # boundaries: r, s on 4k +- 1, ties of exits, near-AP
    for k in range(1, 6):
        for d in (F(0), F(1, 10**5), -F(1, 10**5)):
            for other in (F(2), F(5, 2), F(6), F(7, 3), F(21, 2)):
                for x in (4 * k - 1 + d, 4 * k + 1 + d):
                    for pair in ((min(x, other), max(x, other)),):
                        if pair[0] >= 1:
                            samples.add(pair)
    samples = [p for p in samples if 1 <= p[0] <= p[1]]
    bad, ties, counts = [], 0, {}
    for r, s in samples:
        R, word = wm.cascade(r, s)
        w = "".join(n for n, k in word) or "-"
        rw, rR = rule(r, s)
        if rw == "tie":
            ties += 1
            ok = (R == rR and len(word) == 1)
        else:
            ok = (rw == w and rR == R)
        counts[rw] = counts.get(rw, 0) + 1
        if not ok:
            bad.append((r, s, w, R, rw, rR))
    print(f"samples {len(samples)}; rule != cascade (word or landing): {len(bad)}; exit ties: {ties}")
    print("rule word counts:", dict(sorted(counts.items())))
    for b in bad[:8]:
        print("  FAIL", b)


if __name__ == "__main__":
    main()
