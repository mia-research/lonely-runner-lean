#!/usr/bin/env python3
"""Rules: 1, 13, 15, 18, 22.

ClaudeRoot1NextDec3CheckV1 -- exact Fraction checks for the residual drafts
(ClaudeRoot1NextDec3{Selector,Landing,Tail,Assembly}V1.lean). No cascade run,
no sampling, no floats.

Part A: domain-wide constants on the CLOSED Root1Domain box used by the new
lemmas (affine forms; weak claims need sup <= 0, strict need sup < 0).
Part B: two OPEN boxes showing the slow-return branches X->Y->V2 and X->Y->V1
are nonempty regions satisfying every hypothesis of rn_residual_cascade_fixes
on that branch (strict claims: sup < 0, or sup == 0 with non-constant form).
Run: python3 -I ClaudeRoot1NextDec3CheckV1.py   (exit 0 iff all pass)
"""
from fractions import Fraction as F
import sys

ROOT1 = [(F(2),F(3)),(F(2),F(3)),(F(4),F(5)),(F(5),F(6)),(F(7),F(8)),(F(25),F(26))]

def form(lhs, rhs):
    out = {}
    for k, v in lhs.items():
        out[k] = out.get(k, 0) + F(v)
    for k, v in rhs.items():
        out[k] = out.get(k, 0) - F(v)
    return out

def m(c, i):
    return {i: c}

def k(c):
    return {'c': c}

def sup(L, box):
    s = F(L.get('c', 0)) + F(L.get(0, 0))
    nonconst = False
    for i in range(1, 7):
        a = F(L.get(i, 0))
        if a != 0:
            nonconst = True
        lo, hi = box[i-1]
        s += a * (hi if a > 0 else lo)
    return s, nonconst

DOMAIN = [
    ("X: Y beats Z, 49g5<=17g6", form(m(49,5), m(17,6)), "le"),
    ("Z: x3 upper 49g3<=15g6", form(m(49,3), m(15,6)), "le"),
    ("Z: x4 lower 9g6<=49g4", form(m(9,6), m(49,4)), "le"),
    ("Z: x4 upper 49g4<=15g6", form(m(49,4), m(15,6)), "le"),
    ("Z: x1 upper 49g1<=7g6", form(m(49,1), m(7,6)), "le"),
    ("Z: x5 lap1 lower 9g6<=49g5", form(m(9,6), m(49,5)), "le"),
    ("Z: x5 lap2 upper 49g5<17g6", form(m(49,5), m(17,6)), "lt"),
    ("W: x1 upper 57g1<=7g6", form(m(57,1), m(7,6)), "le"),
    ("W: x3 upper 57g3<=15g6", form(m(57,3), m(15,6)), "le"),
    ("W: x4 lower 9g6<=57g4", form(m(9,6), m(57,4)), "le"),
    ("W: x4 upper 57g4<=15g6", form(m(57,4), m(15,6)), "le"),
    ("W: x5 upper 57g5<=23g6", form(m(57,5), m(23,6)), "le"),
    ("W: x5 lap2 lower 15g6<57g5", form(m(15,6), m(57,5)), "lt"),
    ("Y: x3 upper 17g3<=15g5", form(m(17,3), m(15,5)), "le"),
    ("Y: x4 lower 9g5<=17g4", form(m(9,5), m(17,4)), "le"),
    ("Y: x4 upper 17g4<=15g5", form(m(17,4), m(15,5)), "le"),
    ("Y: x1/x2 lap1 upper 17g2<9g5", form(m(17,2), m(9,5)), "lt"),
    ("Y: x6 lap6 lower 49g5<=17g6", form(m(49,5), m(17,6)), "le"),
    ("Y: x6 lap8 upper 17g6<65g5", form(m(17,6), m(65,5)), "lt"),
    ("Y: V1 beats lap7, 57g1<=9g6", form(m(57,1), m(9,6)), "le"),
    ("Y: V1 beats lap8, 65g1<=9g6", form(m(65,1), m(9,6)), "le"),
    ("Y: V2 beats lap8, 65g2<=9g6", form(m(65,2), m(9,6)), "le"),
    ("V: x1 lower g2<=9g1", form(m(1,2), m(9,1)), "le"),
    ("V1: x2 upper 9g2<=15g1", form(m(9,2), m(15,1)), "le"),
    ("V: x5 lap2 lower 17g2<=9g5", form(m(17,2), m(9,5)), "le"),
    ("V: x6 lap9 lower 73g2<=9g6", form(m(73,2), m(9,6)), "le"),
    ("U: x3 lower 9g6<=65g3", form(m(9,6), m(65,3)), "le"),
    ("U: x3 upper 65g3<=15g6", form(m(65,3), m(15,6)), "le"),
    ("U: x5 lower 17g6<=65g5", form(m(17,6), m(65,5)), "le"),
    ("U: x5 upper 65g5<=23g6", form(m(65,5), m(23,6)), "le"),
]
# Conditional domain facts (need 17g2 > 7g5 >= 49, i.e. g2 > 49/17): checked on
# the restricted closed box g2 in [49/17, 3] (and g1 in [49/17, 3] for V1).
ROOT1_V = [(F(2),F(3)),(F(49,17),F(3)),(F(4),F(5)),(F(5),F(6)),(F(7),F(8)),(F(25),F(26))]
DOMAIN_V = [
    ("V2: x4 lap2 upper 9g4<=23g2 (g2>=49/17)", form(m(9,4), m(23,2)), "le"),
    ("V2: x6 lap10 upper 9g6<=87g2 (g2>=49/17)", form(m(9,6), m(87,2)), "le"),
]

BOX_V2 = [(F(11,5),F(23,10)),(F(119,40),F(299,100)),(F(107,25),F(431,100)),
          (F(142,25),F(143,25)),(F(719,100),F(721,100)),(F(25),F(626,25))]
BOX_V1 = [(F(119,40),F(149,50)),(F(149,50),F(299,100)),(F(107,25),F(431,100)),
          (F(142,25),F(143,25)),(F(719,100),F(721,100)),(F(25),F(626,25))]

def root1_rows():
    return [
        ("2<=g1", form(k(2), m(1,1)), "le"), ("g1<=3", form(m(1,1), k(3)), "le"),
        ("2<=g2", form(k(2), m(1,2)), "le"), ("g2<=3", form(m(1,2), k(3)), "le"),
        ("4<=g3", form(k(4), m(1,3)), "le"), ("g3<=5", form(m(1,3), k(5)), "le"),
        ("5<=g4", form(k(5), m(1,4)), "le"), ("g4<=6", form(m(1,4), k(6)), "le"),
        ("7<=g5", form(k(7), m(1,5)), "le"), ("g5<=8", form(m(1,5), k(8)), "le"),
        ("25<=g6", form(k(25), m(1,6)), "le"), ("g6<=26", form(m(1,6), k(26)), "le"),
        ("g1<=g2", form(m(1,1), m(1,2)), "le"), ("g2<=g3", form(m(1,2), m(1,3)), "le"),
    ]

COMMON = [
    ("ReachesX: 7<g5", form(k(7), m(1,5)), "lt"),
    ("AReached: 7g5<9g4", form(m(7,5), m(9,4)), "lt"),
    ("route G: 39g4<9g6", form(m(39,4), m(9,6)), "lt"),
    ("route G: 9g6<41g4", form(m(9,6), m(41,4)), "lt"),
    ("route G: 7g6<41g3", form(m(7,6), m(41,3)), "lt"),
    ("X5Band lo: 15g3<9g5", form(m(15,3), m(9,5)), "lt"),
    ("X5Band hi: 9g5<17g3", form(m(9,5), m(17,3)), "lt"),
    ("not WBand: 9g6<=55g3", form(m(9,6), m(55,3)), "le"),
]
V2_ROWS = root1_rows() + COMMON + [
    ("x1 clear at Y: 17g1<=7g5", form(m(17,1), m(7,5)), "le"),
    ("x2 blocked at Y: 7g5<17g2", form(m(7,5), m(17,2)), "lt"),
    ("VClear2 x1: 9g1<=7g2", form(m(9,1), m(7,2)), "le"),
    ("VClear2 x3: 9g3<=15g2", form(m(9,3), m(15,2)), "le"),
    ("VClear2 x4: 17g2<=9g4", form(m(17,2), m(9,4)), "le"),
    ("VClear2 x6: 9g6<=79g2", form(m(9,6), m(79,2)), "le"),
]
V1_ROWS = root1_rows() + COMMON + [
    ("x1 blocked at Y: 7g5<17g1", form(m(7,5), m(17,1)), "lt"),
    ("VClear1 x3: 9g3<=15g1", form(m(9,3), m(15,1)), "le"),
    ("VClear1 x4: 17g1<=9g4", form(m(17,1), m(9,4)), "le"),
    ("VClear1 x6: 9g6<=79g1", form(m(9,6), m(79,1)), "le"),
]

def run(name, box, rows, closed):
    ok = True
    for label, L, kind in rows:
        s, nc = sup(L, box)
        if kind == "le":
            good = s <= 0
        else:
            good = s < 0 or (not closed and s == 0 and nc)
        print(f"{name:8s} {'PASS' if good else 'FAIL'} sup={s} :: {label}")
        ok = ok and good
    return ok

def main():
    ok = run("Root1", ROOT1, DOMAIN, True)
    ok = run("Root1V", ROOT1_V, DOMAIN_V, True) and ok
    ok = run("BoxV2", BOX_V2, V2_ROWS, False) and ok
    ok = run("BoxV1", BOX_V1, V1_ROWS, False) and ok
    print("ALL PASS" if ok else "SOME FAIL")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
