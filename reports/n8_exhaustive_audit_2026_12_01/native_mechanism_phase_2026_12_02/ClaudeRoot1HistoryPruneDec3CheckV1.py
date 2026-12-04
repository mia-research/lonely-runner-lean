#!/usr/bin/env python3
"""Rules: 1, 13, 15, 18, 22.

ClaudeRoot1HistoryPruneDec3CheckV1 -- exact Fraction checks of every numeric
constant used by ClaudeRoot1HistoryPruneDec3{V1,ComposeV1}.lean (pruning the
current Root1 tail windows with the actual prefix ReachesX).
Rows tagged 'SURVIVES' check only that the stated bounds leave a nonempty
parameter interval; they are not reachability claims.
No cascade run, no sampling, no floats.
Run: python3 -I ClaudeRoot1HistoryPruneDec3CheckV1.py   (exit 0 iff all pass)
"""
from fractions import Fraction as F
import sys

E_G4 = F(49, 9)        # E branch: 7*7 < 7 g5 < 9 g4
E_G1 = F(343, 153)     # E branch with X1W: 343 < 63 g4 < 153 g1
G1_HI = F(7, 3)        # fresh: 9 g1 <= 7 g2 <= 21

ROWS = [
    # hp_g4_gt5
    ("g4>5, E: 49/9 > 5", E_G4 > 5),
    ("g4>5, F: 7g6>=175 and 7g6<33g4 -> 175/33 > 5", F(175, 33) > 5),
    # hp_fresh_E_g1
    ("E g1 bound: 7*49 = 343 and 9*17 = 153", 7 * 49 == 343 and 9 * 17 == 153),
    # hp_fresh_no_F6c
    ("F6c, E: 111*343/153 > 9*26", 111 * E_G1 > 234),
    ("F6c, F: 7*33 = 231, 33*17 = 561", 7 * 33 == 231 and 33 * 17 == 561),
    ("F6c, F: 9*561 = 5049 < 5439 = 111*49", 9 * 561 == 5049 and 111 * 49 == 5439 and 5049 < 5439),
    # hp_fresh_x5
    ("x5 lap4, E: 153/49 < 31/9", F(153, 49) < F(31, 9)),
    ("x5 lap4, F: 31*31 = 961, 31*9 = 279, 9*9 = 81", 31 * 31 == 961 and 31 * 9 == 279 and 9 * 9 == 81),
    ("x5 lap4, F: 961*49 = 47089 > 45441 = 81*561", 961 * 49 == 47089 and 81 * 561 == 45441 and 47089 > 45441),
    # hp_no_X6Wb
    ("X6Wb, E: 87*49/9 > 17*26", 87 * E_G4 > 442),
    ("X6Wb, F: 561/7 < 87 (17*7 = 119, 17*33 = 561)", F(561, 7) < 87),
    # hp_E_no_X5W
    ("X5W, E: 153/7 < 23 (17*9 = 153)", F(153, 7) < 23),
    # hp_recap_no_W4a: tie g4 = 5 vs 5 < g4 (no constant beyond hp_g4_gt5)
    # survivors (interval nonemptiness only)
    ("SURVIVES F6b, F: 103*49 = 5047 < 5049", 103 * 49 == 5047 and 5047 < 5049),
    ("SURVIVES F6b, E: 343/153 < 234/103", E_G1 < F(234, 103)),
    ("SURVIVES x6 lap12 at V1f, E: max(343/153,225/97) < 7/3", max(E_G1, F(225, 97)) < G1_HI),
    ("SURVIVES x3 lap2 at V1f, E: max(343/153,36/17) < 7/3", max(E_G1, F(36, 17)) < G1_HI),
    ("SURVIVES X5W, F: 17*297/217 = 5049/217 > 23", F(17 * 297, 217) > 23),
    ("SURVIVES X6Wa, E: 49/9 < 442/79", E_G4 < F(442, 79)),
    ("SURVIVES X6Wa, F: 79 < 561/7 < 81", 79 < F(561, 7) < 81),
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
