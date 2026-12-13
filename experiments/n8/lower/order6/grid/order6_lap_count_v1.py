"""Order six: laps of the closest runner at the first isolation (owner, 2026-12-13: runners in one
slot need a proportionate number of laps).  Readings 1 <= b <= c <= d <= e in units of the
subject's closest reading d_min, R = 6t, so laps = d_min * t = R / 6.  The cascade from R = 1
(largest exit) lands at the first lonely instant >= 1 (first_isolation_of_fixed, [L]); exact
rationals.  Search only: samples from several families, then a local search that maximises R.
lon_lap_ge [L] gives laps >= 1/6 at every lonely instant.
"""
import random
from fractions import Fraction as F

def land(r, cap=1000):
    R = F(1)
    for mv in range(cap):
        bl = [(6 * round(x * R / 6) + 1) / x for x in r if abs(x * R - 6 * round(x * R / 6)) < 1]
        if not bl: return R, mv
        R = max(bl)
    return None, cap

def q(x, den=1000): return F(round(x * den), den)


def main():
    pr = random.Random(20261213)
    fam = {}
    def rec(name, r):
        r = sorted(r); r = [x / r[0] for x in r]
        if len(set(r)) < len(r): return None
        R, mv = land(r)
        fam.setdefault(name, []).append((R, mv, r)); return R

    def ratios(rmax):
        v = [F(1)]
        for _ in range(4): v.append(v[-1] * q(pr.uniform(1, rmax)))
        return v

    for _ in range(4000): rec("ratios<=1.5", ratios(1.5))
    for _ in range(4000): rec("ratios<=2", ratios(2))
    for _ in range(4000): rec("ratios<=4", ratios(4))
    for _ in range(3000): rec("log-uniform to 1000", [F(1)] + [q(10 ** pr.uniform(0, 3)) for _ in range(4)])
    for _ in range(3000): rec("near AP (1..5) +-0.5", [F(1)] + [q(k + pr.uniform(-0.5, 0.5)) for k in (2, 3, 4, 5)])
    for _ in range(3000):
        s = pr.sample(range(2, 60), 4); rec("integers <= 60", [F(1)] + [F(x) for x in s])
    rec("E1066 witness", [F(1), F(2), F(615, 212), F(805, 212), F(996, 199)])
    ex = [l.split() for l in open("../colleague/exceptions35.txt") if l.strip() and not l.startswith("#")]
    for row in ex:
        b, c, d = (F(x) for x in row[1:4])
        for ef in (F(1), F(8, 7), F(8, 5), F(3), F(5)): rec("35 exceptions x 5 e", [F(1), b, c, d, ef * d])

    # local search: start from the 30 highest landings, perturb, keep if R does not drop
    pool = sorted((x for v in fam.values() for x in v if x[0] is not None), key=lambda x: -x[0])[:30]
    best = []
    for R0, _, r0 in pool:
        cur, curR = r0, R0
        for _ in range(300):
            cand = [F(1)] + sorted(max(F(1), x * q(1 + pr.uniform(-0.02, 0.02), 100000)) for x in cur[1:])
            if len(set(cand)) < 5: continue
            R, mv = land(cand)
            if R is not None and R >= curR: cur, curR = cand, R
        best.append((curR, cur)); rec("local search", cur)

    print("family, samples, no landing within 1000 moves, max R (laps = R/6), median R, share R>=5, share R>=7")
    for k, v in fam.items():
        Rs = sorted(float(x[0]) for x in v if x[0] is not None); miss = sum(x[0] is None for x in v)
        print(f"{k:<26} {len(v):>6} {miss:>4}  max R {Rs[-1]:.4f} (laps {Rs[-1]/6:.4f})  median {Rs[len(Rs)//2]:.4f}"
              f"  R>=5: {sum(x >= 5 for x in Rs)/len(Rs):.4f}  R>=7: {sum(x >= 7 for x in Rs)/len(Rs):.4f}")
    allv = [x for v in fam.values() for x in v if x[0] is not None]
    top = sorted(allv, key=lambda x: -x[0])[:8]
    print("\nlargest landings found (R exact, laps, moves, readings):")
    for R, mv, r in top:
        print(f"  R = {R} ({float(R):.5f}; laps {float(R)/6:.5f}), {mv} moves, readings {[str(x) for x in r]}")


if __name__ == "__main__":
    main()
