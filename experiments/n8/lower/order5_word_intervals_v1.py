"""Order 5: the lap-word form of lonely components, checked against the path tracker.

Lap word (from an external note supplied by the owner, 2026-12-12, re-derived here): with readings x_i
(the nearest included, x = 1) and R = 5 d_min t, the subject is lonely at R iff every x_i R / 5 has
fractional part in [1/5, 4/5]. For a word m (one integer m_i = floor(x_i R / 5) per reading) the clear
set is the single interval
    C_m = [ max_i (5 m_i + 1)/x_i , min_i (5 m_i + 4)/x_i ],
nonempty iff (5 m_i + 1) x_j <= (5 m_j + 4) x_i for all i, j. Along a straight path in the readings
each inequality is linear in lam, so the set of lam where a word is feasible is an interval.

Check: for each of the 334 targets and each scale A = 1..4, take the same nearest primitive global
start as order5_global_starts_v1. For each global instant R = A u (u = 1..4) take its word
m_i(u) = floor(x_i A u / 5) at the start, and test feasibility at the target. Compare "some global
word feasible at the target" with the tracker's "a global-instant component survives" read from
order5_global_starts_v1.out. Also report, for the word, whether its target interval lies inside the
tracker's window [1, 4A]. Exact Fractions.
"""
from fractions import Fraction as F
import math, re, collections
from order5_displacement_paths_v1 import pick
from order5_global_starts_v1 import nearest_global


def word_interval(xs, m):
    L = max(F(5 * mi + 1) / x for x, mi in zip(xs, m))
    U = min(F(5 * mi + 4) / x for x, mi in zip(xs, m))
    return (L, U) if L <= U else None


def main():
    lines = open("order5_global_starts_v1.out").read().splitlines()
    tracker = []
    for l in lines:
        m = re.match(r"^\S+\s+A=(\d) .*surviving at target: \[(.*)\]$", l)
        if m:
            tracker.append((int(m.group(1)), m.group(2).strip() != ""))
    picks = pick(8, 8)
    k = 0
    agree = collections.Counter()
    any_word = collections.Counter()
    outside = 0
    for w, t, R, word in picks:
        xs1 = [F(1)] + list(t)
        anyw = False
        for A in range(1, 5):
            dist, P0 = nearest_global(list(t), A)
            xs0 = [F(1)] + P0
            feas_in = feas_any = False
            for u in (1, 2, 3, 4):
                Rg = F(A * u)
                m = [math.floor(x * Rg / 5) for x in xs0]
                assert word_interval(xs0, m) is not None
                iv = word_interval(xs1, m)
                if iv is not None:
                    feas_any = True
                    if 1 <= iv[0] and iv[1] <= 4 * A:
                        feas_in = True
                    else:
                        outside += 1
            Atr, surv = tracker[k]
            k += 1
            assert Atr == A
            agree[(A, surv, feas_in, feas_any)] += 1
            anyw = anyw or feas_any
        any_word[anyw] += 1
    print("per scale: (A, tracker survivor, global word feasible at target inside [1,4A], "
          "feasible anywhere) : count")
    for key, v in sorted(agree.items()):
        print(f"  {key}: {v}")
    print(f"targets with some global word feasible at some A <= 4: {any_word[True]} of {len(picks)}")
    print(f"feasible global words whose target interval leaves [1, 4A]: {outside}")


if __name__ == "__main__":
    main()
