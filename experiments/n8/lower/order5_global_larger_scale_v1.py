"""Order 5: the 8 targets with no surviving global-instant component at scales A <= 4
(order5_global_starts_v1.out) rerun at scales A = AMIN2..AMAX2 (arguments: AMAX2 AMIN2 [word]) (A not a multiple of 5; primitive starts, distinct residues mod 5,
lonely set tracked on [1, 4A]). Uses track() and nearest_global() of order5_global_starts_v1.
Exact Fractions.
"""
from fractions import Fraction as F
import sys
from order5_global_starts_v1 import track, nearest_global

AMAX2 = int(sys.argv[1]) if len(sys.argv) > 1 else 8
AMIN2 = int(sys.argv[2]) if len(sys.argv) > 2 else 5
ONLY = sys.argv[3] if len(sys.argv) > 3 else None  # e.g. "bc": rerun only that target
TARGETS = [("b", "229/23", "33414/2231", "937874/60237"), ("b", "51/10", "32/5", "38/5"),
           ("bc", "5", "1088/91", "106282/4277"), ("bd", "59/12", "65/12", "529/60"),
           ("bd", "24/5", "61/10", "38/5"), ("bdc", "621/62", "10624/403", "471743/17329"),
           ("bdcd", "15", "989/45", "671/18"), ("bdcdbc", "136/9", "10607/612", "19787/612")]


def main():
    for w, *ts in TARGETS:
        if ONLY is not None and w != ONLY:
            continue
        t = [F(x) for x in ts]
        found = []
        for A in range(AMIN2, AMAX2 + 1):
            if A % 5 == 0:
                continue  # the nearest gap A is itself 0 mod 5: no start with distinct residues
            dist, P0 = nearest_global(t, A)
            HI = F(4 * A)
            gi = [F(A * u) for u in (1, 2, 3, 4)]
            start, comps, orig, nev = track([F(1)] + P0, [F(1)] + t, HI)
            gstart = {j for j, q in enumerate(start) if any(q[0][0] <= g <= q[1][0] for g in gi)}
            surv = [c[0][0] for c, oo in zip(comps, orig)
                    if any(z[0] == "s" and z[1] in gstart for z in oo)]
            print(f"{w:7s} {ts} A={A} start {[str(x) for x in P0]} dist={float(dist):.4f} events={nev} "
                  f"surviving global-instant components at R ~ {[round(float(x), 4) for x in surv]}",
                  flush=True)
            if surv:
                found.append(A)
        print(f"  -> scales {AMIN2}..{AMAX2} with a survivor: {found}", flush=True)


if __name__ == "__main__":
    main()
