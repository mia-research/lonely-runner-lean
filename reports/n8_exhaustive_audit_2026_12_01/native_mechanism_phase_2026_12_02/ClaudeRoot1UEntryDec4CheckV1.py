#!/usr/bin/env python3
"""Rules: 1, 13, 15, 18, 22.

ClaudeRoot1UEntryDec4CheckV1 -- exact integer/Fraction checks of every
coefficient used by ClaudeRoot1UEntryDec4{V1,TerminalV1}.lean (actual U entry
pruning and the x4 lap-2 clearance at slow landings). No cascade run, no
sampling, no floats.
Run: python3 -I ClaudeRoot1UEntryDec4CheckV1.py   (exit 0 iff all pass)
"""
from fractions import Fraction as F
import sys

ROWS = [
    # Z + U: 15g6<49g5 (x63), 63g5<17g6 (x49)
    ("Z+U: 15*63=945, 63*49=3087, 17*49=833, 945>833",
     15 * 63 == 945 and 63 * 49 == 3087 and 17 * 49 == 833 and 945 > 833),
    # X5 + E + A-direct: 49g5<63g4<81g3 ; 15g3<9g5
    ("X5,E,A: 7*7=49, 9*7=63, 9*9=81", 7 * 7 == 49 and 9 * 7 == 63 and 9 * 9 == 81),
    ("X5,E,A: 49*15=735 > 729=81*9", 49 * 15 == 735 and 81 * 9 == 729 and 735 > 729),
    # X5 + F + A-direct: 49g6<231g4<297g3 ; 105g3<63g5<17g6
    ("X5,F,A: 7*33=231, 33*9=297, 15*7=105", 7 * 33 == 231 and 33 * 9 == 297 and 15 * 7 == 105),
    ("X5,F,A: 49*105=5145 > 5049=297*17", 49 * 105 == 5145 and 297 * 17 == 5049 and 5145 > 5049),
    ("X5,F,A: 3*105=315, 3*17=51 (root form 315g3<51g6)", 3 * 105 == 315 and 3 * 17 == 51),
    # X5 + G: 7g6<41g3 ; 105g3<17g6
    ("X5,G: 7*105=735 > 697=41*17", 7 * 105 == 735 and 41 * 17 == 697 and 735 > 697),
    # W + G: 55g3<9g6 (x7) ; 7g6<41g3 (x9)
    ("W,G: 55*7=385 > 369=41*9", 55 * 7 == 385 and 41 * 9 == 369 and 385 > 369),
    # W + F + A-direct: 2695g3 < 441g6 < 2673g3
    ("W,F,A: 49*55=2695 > 2673=9*297, 49*9=441", 49 * 55 == 2695 and 9 * 297 == 2673 and 49 * 9 == 441 and 2695 > 2673),
    # payoff: 65g4<=15g6, 7g6<65s -> 9g4 < 9*15*65/(65*7) s = 135/7 s <= 23 s
    ("payoff: 9*15/7 = 135/7 < 23", F(9 * 15, 7) == F(135, 7) and F(135, 7) < 23),
    ("payoff lower: 17s <= 7g5 < 9g4 (lap-2 window lower face 8*2+1 = 17)", 8 * 2 + 1 == 17),
    ("payoff upper face 8*2+7 = 23", 8 * 2 + 7 == 23),
    ("s > 0: 7*25 = 175 < 65 s", 7 * 25 == 175),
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
