"""Order 3: the place rule against two independent computations, exact Fractions.

For a subject with readings m <= M (positive; m = d_min), rho = M/m.
  Rule A (no handover):  rho mod 3 in [1, 2]          -> isolation at t = 1/(3m)       (R = 1)
  Rule B (one handover): rho in (3k-1, 3k+1), k >= 1  -> isolation at t = (3k+1)/(3M)  (fast reading's opening)

Compared against
  (1) FIRST: brute-force first lonely instant t > 0 (least left endpoint (j+1/3)/d at which every
      reading is at circular distance >= 1/3). Independent of the cascade.
  (2) CASCADE: the D3 move rule at order 3 in R = 3*m*t units: a reading r = d/m is in the way at R
      when R*r is within 1 of a multiple of 3; move to the largest exit; stop when none is in the way.

Also records, per arrangement of three positive distinct speeds, every subject's outcome, the move
count, and (for outcome B) the slow reading's view coordinate (3k+1)/rho, which the derivation says
lies in (1, 2).
"""
from fractions import Fraction as F
import itertools, random, math

THIRD = F(1, 3)


def cd(x):
    f = x - math.floor(x)
    return min(f, 1 - f)


def lonely(ds, t):
    return all(cd(d * t) >= THIRD for d in ds)


def first_lonely(ds):
    # candidates (j + 1/3)/d in increasing order; the lonely set is closed, so its least point is
    # the left end of some reading's clear arc.
    # exhaustive over t in (0, 1/m]; a miss is reported, not assumed away.
    m = min(ds)
    cands = []
    for d in ds:
        for j in range(0, math.floor(d / m) + 2):
            t = F(3 * j + 1, 3) / d
            if t <= 1 / m:
                cands.append(t)
    for t in sorted(set(cands)):
        if t > 0 and lonely(ds, t):
            return t
    raise RuntimeError("no lonely instant in (0, 1/d_min]")


def cascade(ds):
    m = min(ds)
    rs = [d / m for d in ds]
    R = F(1)
    moves = 0
    while True:
        exits = []
        for r in rs:
            x = R * r
            k = round(x / 3)
            if abs(x - 3 * k) < 1:
                exits.append(F(3 * k + 1) / r)
        if not exits:
            return R / (3 * m), moves
        R = max(exits)
        moves += 1


def rule(ds):
    m, M = min(ds), max(ds)
    rho = M / m
    r3 = rho - 3 * math.floor(rho / 3)
    if 1 <= r3 <= 2:
        return "A", 1 / (3 * m), None
    k = round(rho / 3)
    assert 3 * k - 1 < rho < 3 * k + 1 and k >= 1
    return "B", F(3 * k + 1) / (3 * M), F(3 * k + 1) / rho


def subject_readings(speeds, i):
    return [abs(speeds[j] - speeds[i]) for j in range(3) if j != i]


def check_arrangement(speeds, log):
    out = []
    for i in range(3):
        ds = subject_readings(speeds, i)
        typ, t_rule, slow_coord = rule(ds)
        t_first = first_lonely(ds)
        t_casc, moves = cascade(ds)
        ok = (t_rule == t_first == t_casc) and lonely(ds, t_rule)
        ok = ok and ((typ == "A" and moves == 0) or (typ == "B" and moves == 1))
        if typ == "B":
            ok = ok and (1 < slow_coord <= 2)
        if not ok:
            log.append((speeds, i, typ, t_rule, t_first, t_casc, moves, slow_coord))
        out.append((typ, moves, slow_coord))
    return out


def main():
    random.seed(20261212)
    log = []
    n = 0
    counts = {"A": 0, "B": 0}
    max_slow = F(0)
    # 1. random rational arrangements
    for _ in range(4000):
        q = random.randint(1, 60)
        a = F(random.randint(1, 300), q)
        g1 = F(random.randint(1, 400), random.randint(1, 40))
        g2 = F(random.randint(1, 400), random.randint(1, 40))
        sp = [a, a + g1, a + g1 + g2]
        for typ, mv, sc in check_arrangement(sp, log):
            counts[typ] += 1
            if sc is not None:
                max_slow = max(max_slow, sc)
        n += 1
    # 2. boundary and near-boundary gap ratios lambda = g2/g1 (rho_a = 1 + lambda etc.)
    eps = [F(0), F(1, 10**6), -F(1, 10**6), F(1, 997), -F(1, 997)]
    special = [F(1), F(2), F(3), F(4), F(5), F(6), F(7), F(1, 2), F(1, 3), F(1, 4), F(2, 3), F(3, 2)]
    for lam0 in special:
        for e in eps:
            lam = lam0 + e
            if lam <= 0:
                continue
            for a in (F(1), F(7, 3), F(100)):
                sp = [a, a + 1, a + 1 + lam]
                for typ, mv, sc in check_arrangement(sp, log):
                    counts[typ] += 1
                    if sc is not None:
                        max_slow = max(max_slow, sc)
                n += 1
    # 3. near the AP: lambda = 1 + e, which subject is displaced and where
    near = []
    for e in (F(1, 10), F(1, 100), F(1, 10**4), -F(1, 10), -F(1, 100), -F(1, 10**4)):
        sp = [F(5), F(6), F(6) + 1 + e]
        res = []
        for i in range(3):
            ds = subject_readings(sp, i)
            typ, t, sc = rule(ds)
            res.append((("a", "b", "c")[i], typ, t))
        near.append((e, res))
    print(f"arrangements checked: {n}; subject-instances: {sum(counts.values())}")
    print(f"outcome A (lonely at R=1, no move): {counts['A']}; outcome B (one move): {counts['B']}")
    print(f"disagreements rule/first-lonely/cascade/move-count/slow-coordinate: {len(log)}")
    for row in log[:10]:
        print("  FAIL", row)
    print(f"largest slow-reading view coordinate (3k+1)/rho over outcome B: {max_slow} = {float(max_slow)}")
    print("near the AP (speeds 5, 6, 7+e): subject, outcome, isolation instant")
    for e, res in near:
        print(f"  e = {e}: " + "; ".join(f"{s}: {typ} t={t} ({float(t):.6f})" for s, typ, t in res))


if __name__ == "__main__":
    main()
