#!/usr/bin/env python3
"""Rules: 1, 13, 15, 18, 22.

ClaudeRoot1X4RollingDec3CheckV1 -- exact Fraction checks of every numeric
constant used by ClaudeRoot1X4RollingDec3{Phase,Move,Compose}V1.lean (X4 = 17/g4
after the selected V2 -> X4 step). No cascade run, no sampling, no floats.
Run: python3 -I ClaudeRoot1X4RollingDec3CheckV1.py   (exit 0 iff all pass)
"""
from fractions import Fraction as F
import sys

G4_HI = F(17 * 3, 9)          # 9 g4 < 17 g2 <= 51
G1_HI_FRESH = F(7 * 3, 9)     # 9 g1 <= 7 g2 <= 21 (fresh x1 under X4Sel)

ROWS = [
    ("g4 upper under B4: 17/3", G4_HI == F(17, 3)),
    ("X4 x0 lap0: 6 <= 17 and 17 <= 7*5", F(6) <= 17 and F(17) <= 35),
    ("X4 x2 lap1 upper: 17*3 <= 15*5", F(51) <= 75),
    ("X4 x3 lap1 lower: 9*6 <= 17*4", F(54) <= 68),
    ("X4 x3 direct entry: 17*(153*9/15)/105 <= 15",
        17 * F(153 * 9, 15) / 105 <= 15),
    ("X4 x3 W entry: 17*234/55 < 15*5", F(17 * 234, 55) < 75),
    ("X4 x3 Z entry excluded: 375/49 > 51/7", F(375, 49) > F(51, 7)),
    ("X4 x1 lap0 lower: 6 <= 17*2", F(6) <= 34),
    ("X4 x1 lap1 upper: 17*3 <= 15*5", F(51) <= 75),
    ("X4 x5 lap2 lower: 6 < 7", F(6) < 7),
    ("X4 x5 lap3 upper: 17*8 <= 31*5", F(136) <= 155),
    ("X4 x6 lap9 lower: 73*(17/3) <= 17*25", 73 * G4_HI <= 425),
    ("X4 x6 lap11 upper: 17*26 <= 95*5", F(442) <= 475),
    ("fresh x1 beats x5: 25*(7/3) < 9*7", 25 * G1_HI_FRESH < 63),
    ("fresh x1 beats x6 lap10: 81*(7/3) <= 9*25", 81 * G1_HI_FRESH <= 225),
    ("fresh x1 beats x6 lap11: 89*(7/3) <= 9*25", 89 * G1_HI_FRESH <= 225),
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
