"""Exact chamber supremum, certificate and binding blocks for the largest landing found at each
order (lap_by_order_v2.out readings, four decimals, taken as exact rationals; the word is the
cascade's on those rationals, which may differ from the unrounded search point).  Uses
lap_chamber_lp_v1 (solve, certify, chamber_rows)."""
from fractions import Fraction as F
from lap_chamber_lp_v1 import solve, certify, chamber_rows

CASES = {
    4: ["1.0", "2.0945", "3.0001"],
    5: ["1.0", "1.7778", "2.6667", "4.0001"],
    6: ["1.0", "2.4209", "2.8947", "3.8125", "5.0001"],
    7: ["1.0", "2.542", "3.553", "4.3014", "4.7376", "6.0091"],
    8: ["1.0", "2.5472", "3.3136", "4.1775", "4.5344", "5.6529", "7.0426"],
}
for n, rs in CASES.items():
    r = [F(x) for x in rs]
    R, w, res, x, sol, num, js = solve(r, n)
    cert = certify(r, n)
    print(f"n={n}: instance landing {float(R):.6f} (laps {float(R)/n:.6f}), {len(w)} moves, last setter index {js} lap {w[-1][1]}")
    if cert:
        bound, supR, y = cert
        print(f"   CERTIFIED chamber sup R = {supR} = {float(supR):.6f}; laps <= {supR / n} = {float(supR / n):.6f}")
        R0, w0, rows = chamber_rows(r, n)
        for row, v in zip(rows, y):
            if v > 0:
                print("     binding:", " + ".join(f"{c}*x{j}" for j, c in enumerate(row) if c != 0), "<= 0   (y =", v, ")")
    else:
        print(f"   no exact certificate; LP sup R {num / res.fun if res.status == 0 else None}")

# Orders 5 and 6 at full precision: order 5 re-climbed from the v2 shape (seeded), order 6 from
# order6_lap_extreme_word_v1 (five-decimal readings, landing 1250000/144739).
if __name__ == "__main__":
    import random
    from lap_by_order_v1 import climb
    pr = random.Random(5)
    R5, r5 = climb([1, 1.7778, 2.6667, 4.0002], 5, pr, 1500)
    extra = {5: r5, 6: [F(1), F("2.38829"), F("2.89478"), F("3.79955"), F("5.00003")]}
    for n, r in extra.items():
        R, w, res, x, sol, num, js = solve(r, n); cert = certify(r, n)
        print(f"full precision n={n}: readings {[str(v) for v in r]}; landing {float(R):.6f} (laps {float(R)/n:.6f}), {len(w)} moves")
        if cert:
            bound, supR, y = cert
            print(f"   CERTIFIED chamber sup R = {supR} = {float(supR):.6f}; laps <= {supR / n} = {float(supR / n):.6f}")
            R0, w0, rows = chamber_rows(r, n)
            for row, v in zip(rows, y):
                if v > 0: print("     binding:", " + ".join(f"{c}*x{j}" for j, c in enumerate(row) if c != 0), "<= 0   (y =", v, ")")
