#!/usr/bin/env python3
"""Rules: 1, 13, 15, 18, 22.

ClaudeRoot1RollingDec3CheckV1 -- exact Fraction checks of every numeric constant
used by ClaudeRoot1RollingDec3{V2Phase,V1Landing,V2Select,Compose}V1.lean.
No cascade run, no sampling, no floats. Each row is a closed rational
comparison; the Lean files derive the same facts by linarith.
Run: python3 -I ClaudeRoot1RollingDec3CheckV1.py   (exit 0 iff all pass)
"""
from fractions import Fraction as F
import sys

G2_LO = F(49, 17)          # 17 g2 > 7 g5 >= 49        (Y -> V2 return)
G1_LO = F(7, 9) * G2_LO    # 9 g1 > 7 g2  => g1 > 343/153 (x1 returns at V2)

ROWS = [
    ("g1 lower bound equals 343/153", G1_LO == F(343, 153)),
    # V2 = 9/g2
    ("V2 x0 lap0: 9 <= 7*2", F(9) <= 7 * 2),
    ("V2 x1 lap0 lower: 3 <= 9*2", F(3) <= 9 * 2),
    ("V2 x5 lap2 lower: 17*3 <= 9*7", F(17 * 3) <= 9 * 7),
    ("V2 x5 lap2 upper: 9*(17/7) <= 23", 9 * F(17, 7) <= 23),
    ("V2 x4 lap2 upper: 9*6 <= 23*g2_lo", F(54) <= 23 * G2_LO),
    ("V2 x4 always >= lap1 top: 9*5 >= 15*3", F(45) >= 15 * 3),
    ("V2 x6 lap9 lower: 73*3 <= 9*25", F(73 * 3) <= 9 * 25),
    ("V2 x6 lap10 upper: 9*26 <= 87*g2_lo", F(9 * 26) <= 87 * G2_LO),
    # V1 = 9/g1
    ("V1 x0 lap0: 3 <= 9 and 9 <= 7*2", F(3) <= 9 and F(9) <= 14),
    ("V1 x2 lap1 upper: 81/7 <= 15", F(81, 7) <= 15),
    ("V1 x3 lap2 upper: 9*5 <= 23*2", F(45) <= 46),
    ("V1 x3 lap1 lower: 9*3 <= 9*4", F(27) <= 36),
    ("V1 x4 never lap3+: 9*6 < 25*g1_lo", F(54) < 25 * G1_LO),
    ("V1 x5 lap2 lower: 153/7 >= 17", F(153, 7) >= 17),
    ("V1 x5 below lap4: 1377/49 <= 31", F(1377, 49) <= 31),
    ("V1 x6 lap9 lower: 73*3 <= 9*25", F(219) <= 225),
    ("V1 x6 below 105: 9*26 < 105*g1_lo", F(234) < 105 * G1_LO),
    # history reductions
    ("x4a tie: 9*5 == 15*3", F(45) == 15 * 3),
    ("x4b: 23*(7/9) >= 17", 23 * F(7, 9) >= 17),
    ("x4b: 23*g1 < 54 is consistent with g1 > g1_lo", 23 * G1_LO < 54),
    # selector ratios
    ("sel V1>=x4>=x6 chain: 9*17 == 153", 9 * 17 == 153),
]

def main():
    ok = True
    for label, good in ROWS:
        print(f"{'PASS' if good else 'FAIL'} :: {label}")
        ok = ok and bool(good)
    print("ALL PASS" if ok else "SOME FAIL")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
