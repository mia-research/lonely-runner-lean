"""Order 5: what separates the 8 targets where no global-instant component survives
(order5_global_starts_v1.out, "NO SURVIVOR") from the 326 where one does, at some scale A <= 4.

Feature tested: the distance of each reading b, c, d from the nearest positive multiple of 5 (a reading
at a multiple of 5 is in the way at every R = integer, which is where the scale-1 global instants are).
Also: targets with two readings within 1/5 of a multiple of 5, and how many of the E1045 rounding starts
are global isolations. Reads the survival flags from order5_global_starts_v1.out in target order and recomputes the targets
with pick() (same seed). Exact Fractions; distances printed as floats for display.
"""
from fractions import Fraction as F
import re, collections
from order5_displacement_paths_v1 import pick


def d5(x):
    m = max(1, round(x / 5))
    return abs(x - 5 * m)


def main():
    lines = open("order5_global_starts_v1.out").read().splitlines()
    surv = []
    cur = []
    for l in lines:
        m = re.match(r"^\S+\s+A=(\d) .*surviving at target: \[(.*)\]$", l)
        if m:
            cur.append(m.group(2).strip() != "")
            if m.group(1) == "4":
                surv.append(any(cur))
                cur = []
    picks = pick(8, 8)
    assert len(picks) == len(surv)
    bins = collections.Counter()
    rows = []
    for (w, t, R, word), s in zip(picks, surv):
        db, dc, dd = (d5(x) for x in t)
        m = min(db, dc, dd)
        rows.append((m, db, s, w, t))
        bins[(min(int(m * 20), 10), s)] += 1
    print("min over b, c, d of the distance to the nearest positive multiple of 5, in steps of 0.05:")
    for k in range(11):
        lo = k / 20
        print(f"  [{lo:.2f}, {lo + 0.05:.2f}{')' if k < 10 else '+'}: survives {bins[(k, True)]}, "
              f"no survivor {bins[(k, False)]}")
    print("no-survivor targets: (reading nearest a multiple of 5, its distance)")
    for m, db, s, w, t in rows:
        if not s:
            names = "bcd"
            i = min(range(3), key=lambda j: d5(t[j]))
            print(f"  {w:8s} {[str(x) for x in t]}  reading {names[i]} = {float(t[i]):.4f}, "
                  f"distance {d5(t[i])} ~{float(d5(t[i])):.4f}")
    two = [r for r in rows if sum(1 for x in r[4] if d5(x) <= F(1, 5)) >= 2]
    print(f"targets with at least two of b, c, d within 1/5 of a multiple of 5: {len(two)}; "
          f"of these no survivor at A <= 4: {sum(1 for r in two if not r[2])}")
    for r in two:
        print(f"  {r[3]:8s} {[str(x) for x in r[4]]} survivor at some A <= 4: {r[2]}")
    glob = sum(1 for r in rows
               if len({0, 1} | {max(1, round(x)) % 5 for x in r[4]}) == 5
               and len({max(1, round(x)) % 5 for x in r[4]}) == 3)
    print(f"E1045 rounding starts (readings rounded, at least 1) that are global isolations "
          f"(0, 1, B, C, D distinct mod 5): {glob} of {len(rows)}")
    # E1045's 47 grid exceptions whose rounded start WAS a global isolation: survival here?
    L = open("order5_displacement_paths_v1.out").read().splitlines()
    srv = {(r[3], tuple(r[4])): r[2] for r in rows}
    print("E1045 grid exceptions (landing born on the path) whose rounded start was a global isolation:")
    for l in L:
        m = re.match(r"^grid\s+(\S+)\s+b=\s*(\S+) c=\s*(\S+) d=\s*(\S+) R\*=(\S+) .*first \{([^}]*)\}", l)
        if not m:
            continue
        w, b, c, d, R, f = m.groups()
        t = (F(b), F(c), F(d))
        g = [max(1, round(x)) for x in t]
        if sorted(x % 5 for x in [1] + g) == [1, 2, 3, 4] and not f.startswith("u="):
            print(f"  {w:8s} {[b, c, d]} global-instant survivor at some A <= 4 (order5_global_starts_v1): "
                  f"{srv[(w, t)]}")
    near = [r for r in rows if r[1] <= F(1, 5)]
    print(f"targets with b within 1/5 of a multiple of 5: {len(near)}; of these no survivor: "
          f"{sum(1 for r in near if not r[2])}")


if __name__ == "__main__":
    main()
