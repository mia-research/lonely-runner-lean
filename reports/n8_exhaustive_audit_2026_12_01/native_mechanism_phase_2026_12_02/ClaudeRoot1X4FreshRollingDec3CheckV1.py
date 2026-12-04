#!/usr/bin/env python3
"""Rules: 1, 13, 15, 18, 22.

ClaudeRoot1X4FreshRollingDec3CheckV1 -- exact Fraction checks of every numeric
constant used by ClaudeRoot1X4FreshRollingDec3{Phase,Compose}V1.lean (fresh
V1f = 9/g1 after Y -> V2 -> X4). Rows marked 'window not excluded' only check
that the stated derived bounds leave the window's parameter range nonempty as
an interval of g1 (or g5); they are not reachability claims.
No cascade run, no sampling, no floats.
Run: python3 -I ClaudeRoot1X4FreshRollingDec3CheckV1.py   (exit 0 iff all pass)
"""
from fractions import Fraction as F
import sys

G1_LO = F(35, 17)   # 17 g1 > 7 g4 >= 35
G1_HI = F(7, 3)     # 9 g1 <= 7 g2 <= 21

ROWS = [
    ("g1 range nonempty: 35/17 < 7/3", G1_LO < G1_HI),
    ("x0 lap0: 3 <= 9 <= 7*2", F(3) <= 9 <= 14),
    ("x2 lap1 upper: 9*153/105 <= 15", 9 * F(153, 105) <= 15),
    ("x2 lap1 lower: 9*(9/7) >= 9", 9 * F(9, 7) >= 9),
    ("x4 lap2 upper: 9*17/7 <= 23", 9 * F(17, 7) <= 23),
    ("x3 above lap1: 15*(7/3) < 9*4", 15 * G1_HI < 36),
    ("x3 lap2 upper: 9*5 <= 23*2", F(45) <= 46),
    ("x5 lap3 lower: 25*(7/3) <= 9*7", 25 * G1_HI <= 63),
    ("x5 below lap4 top: 9*17*153/(7*105) < 33", F(9 * 17 * 153, 7 * 105) < 33),
    ("x6 above 95: 95*(7/3) < 9*25", 95 * G1_HI < 225),
    ("x6 below 119: 9*26 <= 119*(35/17)", F(234) <= 119 * G1_LO),
    ("selector: 97*8 < 33*25 (x5 lap4 opening beats x6 lap12)", F(97 * 8) < 33 * 25),
    ("selector: 17*26 < 113*4 (x3 lap2 opening beats x6 lap14)", F(17 * 26) < 113 * 4),
    ("x3 window not excluded: 9*4 < 17*(7/3)", F(36) < 17 * G1_HI),
    ("x5 window not excluded: 31*(35/17)/9 < 51/7", 31 * G1_LO / 9 < F(51, 7)),
    ("x6 lap12 window not excluded: 225/97 < 7/3", F(225, 97) < G1_HI),
    ("x6 lap14 window not excluded: 35/17 < 234/111", G1_LO < F(234, 111)),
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
