"""The AP (1,2,3,4,5,6) with one runner off its slot: speed 6 replaced by 6 + eps.  Exact (Fraction), order six.
At the events L + u/6 (u = 1, 5) the off runner sits at -/+ eps (L + u/6) from its own slot 0, i.e. inside the
radius of a neighbouring slot (runner 1 or 5), and drifts by eps per lap; no grand return.
Reports: (A) the off runner's slot offset at the events of laps 0..3 and which runners are isolated there;
(B) each runner's first lonely instant as subject (the cascade landing, E1085) and its setter;
(C) the first global isolation (all pairs >= 1/6) up to T = 2/|eps| + 2, with the off runner's offset at that instant."""
import math
from fractions import Fraction as F
exec(open("offslot_single_v1.py").read().split("def show")[0].split('"""', 2)[2])
for eps in (F(1, 50), F(-1, 50), F(1, 200), F(-1, 200)):
    v = [F(k) for k in (1, 2, 3, 4, 5)] + [6 + eps]; off = v[-1]
    print(f"=== speeds 1..5 and {off}")
    for L in range(4):
        for u in (1, 5):
            t = L + F(u, N); p = (off * t) % 1; sp = p if p <= F(1, 2) else p - 1
            print(f"  t = {L} + {u}/6: off runner at signed offset {sp} from slot 0; isolated {[str(x) for x in iso_at(v, t)]}")
    for i, s in enumerate(v):
        ds = sorted({abs(x - s) for j, x in enumerate(v) if j != i})
        land, word = cascade(ds)
        print(f"  subject {s}: lands {land} (~{float(land):.5f}); setters {[str(w) for w in word]}")
    T = 2 / abs(eps) + 2; g = first_global(v, T)
    if g is None: print(f"  no global isolation up to t = {T}")
    else:
        p = (off * g) % 1
        print(f"  first global isolation t = {g} (~{float(g):.4f}, lap {math.floor(g)}, phase in lap {g - math.floor(g)}); |eps| t = {abs(eps) * g}; off runner at {p}; positions {[str((x * g) % 1) for x in v]}")
