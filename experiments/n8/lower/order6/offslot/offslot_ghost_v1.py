"""Owner's scenario (chat 2026-12-14): speeds 1,2,3,4,5 and 5 + delta, with a ghost runner at 6 as the pacer of
the vacant GRID site.  Exact (Fraction), order six, threshold 1/6.
(A) delta = 1/10: at the events L + u/6 (u = 1, 5), laps 0..3, the positions of runners 1..5, the ghost and the off
    runner; the off runner's signed offset from runner 5's site and from the ghost's site.  Minor return of 1..5 and
    the ghost at every integer t; the off runner starts each lap delta further ahead.
(B) For delta in a list: subjects 5 + delta and 5.  First lonely instant T (= cascade landing, E1085); T versus
    T* = 1/(6 delta), the instant the off runner is first 1/6 ahead of runner 5 (leaves runner 5's radius);
    whether T is an opening (j + 1/6)/delta of the slow reading delta, and which j; the subject's readings at T as
    multiples of 1/6 when they are (an exact GRID position) or as residues otherwise."""
import math
from fractions import Fraction as F
exec(open("offslot_single_v1.py").read().split("def show")[0].split('"""', 2)[2])
d = F(1, 10); v = [F(k) for k in (1, 2, 3, 4, 5)]; off = 5 + d
print("(A) delta = 1/10, ghost at 6")
for L in range(4):
    for u in (1, 5):
        t = L + F(u, 6)
        pos = {str(x): (x * t) % 1 for x in v + [F(6)]}; po = (off * t) % 1
        s5 = po - pos["5"]; s5 = s5 - round(s5); sg = po - pos["6"]; sg = sg - round(sg)
        print(f"  t = {L} + {u}/6: runners 1..5 at {[str(pos[str(x)]) for x in v]}, ghost at {pos['6']}; off runner at {po}: "
              f"offset {s5} from runner 5, {sg} from the ghost; isolated {[str(x) for x in iso_at(v + [off], t)]}")
print("(B) subjects 5 + delta and 5")
def grid_desc(ds, t):
    out = []
    for x in ds:
        p = (x * t) % 1
        out.append(f"{p*6}/6" if (p * 6).denominator == 1 else f"{p}")
    return out
for den in list(range(2, 13)) + [15, 20, 30]:
    for num in range(1, den):
        if math.gcd(num, den) != 1: continue
        d = F(num, den)
        if d >= 1: continue
        V = [F(k) for k in (1, 2, 3, 4, 5)] + [5 + d]
        for s in (5 + d, F(5)):
            ds = sorted({abs(x - s) for x in V if x != s})
            T = first_lonely(ds, 30 / d + 30); Ts = 1 / (6 * d)
            jj = d * T - F(1, 6); isop = jj.denominator == 1
            print(f"  delta {d}, subject {s}: T = {T} (~{float(T):.4f}), T* = {Ts}, T/T* = {T / Ts}; "
                  f"opening of delta: {'j = ' + str(jj) if isop else 'no'}; readings at T: {grid_desc(ds, T)}")
