"""Order six, high speed: b-phase instants R = (6j + phi)/b in [1, 5], phi in a finite set; exact (Fraction).
Rule 10 for order6_bcentre_v1 (phi = 3 only): at phi = 3 a reading q with q/b an even integer k has qR = k(6j+3)/... ≡ 0
mod 6 at every centre (blocked at every one).  Here: (a) the phase-lock test - for each b-centre failure, the nearest
rational s/r (r <= 4) to each ratio q/b and its distance; (b) coverage with phi in {3, 2, 4}, and with phi in
{3, 2, 4, 3/2, 5/2, 7/2, 9/2}; failures listed with the same nearest-rational data.  Same samplers and seed as
order6_bcentre_v1."""
import random, math
from fractions import Fraction as F
from collections import Counter
exec(open("order6_bcentre_v1.py").read().split("random.seed(20261214)")[0].split('"""', 2)[2])
def inst(b, phis):
    out = []
    for phi in phis:
        j = max(math.ceil((b - phi) / 6), 0)
        while F(6 * j) + phi <= 5 * b:
            R = (F(6 * j) + phi) / b
            if R >= 1: out.append(R)
            j += 1
    return sorted(out)
def near(x):
    best = None
    for r in (1, 2, 3, 4):
        s = round(x * r); dist = abs(x - F(s, r))
        if best is None or dist < best[2]: best = (s, r, dist)
    return best
def lockdesc(b, c, d, e):
    parts = []
    for name, q in (("c", c), ("d", d), ("e", e)):
        s, r, dist = near(q / b)
        parts.append(f"{name}/b~{s}/{r} (|diff|*b={float(dist*b):.3f})")
    return ", ".join(parts)
random.seed(20261214)
samples = {reg: [sample(reg) for _ in range(N)] for reg, N in (("C", 3000), ("D", 1500), ("S", 3000))}
for label, phis in (("phi=3", [F(3)]), ("phi in {2,3,4}", [F(2), F(3), F(4)]),
                    ("phi in {3/2,...,9/2}", [F(k, 2) for k in range(3, 10)])):
    for reg, S in samples.items():
        fails = [x for x in S if not any(all(cd(q * R / 6) >= F(1, 6) for q in x[1:]) for R in inst(x[0], phis))]
        print(f"{label:22s} region {reg}: failures {len(fails)} of {len(S)}")
        if label != "phi=3":
            for b, c, d, e in fails[:6]:
                print(f"      b={float(b):.3f} offsets {float(c-b):.3f}, {float(d-b):.3f}, {float(e-b):.3f}; {lockdesc(b, c, d, e)} (rounded)")
        else:
            lock = sum(1 for b, c, d, e in fails if any(near(q / b)[1] == 1 and near(q / b)[0] % 2 == 0 and near(q / b)[2] * b < 1 for q in (c, d, e)))
            print(f"      of these, some q/b within 1/b of an even integer: {lock}")
