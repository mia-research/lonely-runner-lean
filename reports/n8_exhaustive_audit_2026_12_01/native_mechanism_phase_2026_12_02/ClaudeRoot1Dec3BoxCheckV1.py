#!/usr/bin/env python3
"""Rules: 1, 13, 15, 18, 22.

ClaudeRoot1Dec3BoxCheckV1 -- exact Fraction check of every linear inequality
used by the box theorems in ClaudeRoot1Dec3HandoverV1.lean and
ClaudeRoot1Dec3ResidualStepV1.lean. No cascade, no sampling, no floats.

Method: each claim is  L(g) < 0  or  L(g) <= 0  with L affine in g1..g6 (g0=1).
Over a product of intervals the supremum of an affine form is attained at the
endpoint chosen per sign of each coefficient. On an OPEN box a non-constant
affine form is strictly below its closed-box supremum, so
  strict claim holds on the open box  iff  sup < 0, or sup == 0 and L non-constant;
  weak claim holds                    iff  sup <= 0.
Run:  python3 -I ClaudeRoot1Dec3BoxCheckV1.py   (exit 0 iff every claim holds)
"""
from fractions import Fraction as F
import sys

BOXES = {
    "BoxE":   [(F(12,5),F(5,2)),(F(27,10),F(14,5)),(F(23,5),F(47,10)),
               (F(26,5),F(53,10)),(F(38,5),F(77,10)),(F(127,5),F(51,2))],
    "BoxAX":  [(F(12,5),F(5,2)),(F(27,10),F(14,5)),(F(97,20),F(99,20)),
               (F(29,5),F(59,10)),(F(71,10),F(36,5)),(F(126,5),F(253,10))],
    "BoxAGX": [(F(12,5),F(5,2)),(F(27,10),F(14,5)),(F(443,100),F(9,2)),
               (F(29,5),F(59,10)),(F(71,10),F(36,5)),(F(129,5),F(259,10))],
    "BoxXY":  [(F(12,5),F(5,2)),(F(27,10),F(14,5)),(F(439,100),F(441,100)),
               (F(137,25),F(138,25)),(F(369,50),F(371,50)),(F(1279,50),F(1281,50))],
}

def form(lhs, rhs):
    """lhs, rhs: dict index->coeff, key 'c' for constant. Returns lhs-rhs."""
    out = {}
    for k, v in lhs.items():
        out[k] = out.get(k, 0) + F(v)
    for k, v in rhs.items():
        out[k] = out.get(k, 0) - F(v)
    return out

def sup(L, box):
    s = F(L.get('c', 0)) + F(L.get(0, 0))  # g0 = 1
    nonconst = False
    for i in range(1, 7):
        a = F(L.get(i, 0))
        if a != 0:
            nonconst = True
        lo, hi = box[i-1]
        s += a * (hi if a > 0 else lo)
    return s, nonconst

def g(i, c=1):
    return {i: c}

def k(c):
    return {'c': c}

# Root1Domain (weak bounds) common to all boxes
def root1_claims():
    return [
        ("2<=g1", form(k(2), g(1)), "le"), ("g1<=3", form(g(1), k(3)), "le"),
        ("2<=g2", form(k(2), g(2)), "le"), ("g2<=3", form(g(2), k(3)), "le"),
        ("4<=g3", form(k(4), g(3)), "le"), ("g3<=5", form(g(3), k(5)), "le"),
        ("5<=g4", form(k(5), g(4)), "le"), ("g4<=6", form(g(4), k(6)), "le"),
        ("7<=g5", form(k(7), g(5)), "le"), ("g5<=8", form(g(5), k(8)), "le"),
        ("25<=g6", form(k(25), g(6)), "le"), ("g6<=26", form(g(6), k(26)), "le"),
        ("g1<=g2", form(g(1), g(2)), "le"), ("g2<=g3", form(g(2), g(3)), "le"),
    ]

def lt(a, b):   # a < b
    return form(a, b)

def mul(c, i):
    return {i: c}

CLAIMS = {
    "BoxE": root1_claims() + [
        ("7<g5", lt(k(7), g(5)), "lt"),
        ("9g4<=7g5 (x4 clear at E)", form(mul(9,4), mul(7,5)), "le"),
        ("not topE: 9g6<=31g5", form(mul(9,6), mul(31,5)), "le"),
        ("complement A: 7g4<9g3", lt(mul(7,4), mul(9,3)), "lt"),
        ("complement G: 7g6<41g3", lt(mul(7,6), mul(41,3)), "lt"),
    ],
    "BoxAX": root1_claims() + [
        ("7<g5", lt(k(7), g(5)), "lt"),
        ("7g5<9g4 (E->A)", lt(mul(7,5), mul(9,4)), "lt"),
        ("7g4<9g3 (x3 blocked at A; complement A)", lt(mul(7,4), mul(9,3)), "lt"),
        ("g3<g4", lt(g(3), g(4)), "lt"),
        ("XClear(a): 9g5<=15g3", form(mul(9,5), mul(15,3)), "le"),
        ("XClear(b): 9g6<=47g3", form(mul(9,6), mul(47,3)), "le"),
        ("XClear(c): 9g6<=55g3", form(mul(9,6), mul(55,3)), "le"),
    ],
    "BoxAGX": root1_claims() + [
        ("7<g5", lt(k(7), g(5)), "lt"),
        ("7g5<9g4 (E->A)", lt(mul(7,5), mul(9,4)), "lt"),
        ("9g3<=7g4 (x3 clear at A; A guard holds)", form(mul(9,3), mul(7,4)), "le"),
        ("topA lo: 39g4<9g6", lt(mul(39,4), mul(9,6)), "lt"),
        ("topA hi: 9g6<41g4", lt(mul(9,6), mul(41,4)), "lt"),
        ("7g6<41g3 (x3 blocked at G; complement G)", lt(mul(7,6), mul(41,3)), "lt"),
        ("XClear(a): 9g5<=15g3", form(mul(9,5), mul(15,3)), "le"),
        ("XClear(b): 49g3<=9g6", form(mul(49,3), mul(9,6)), "le"),
        ("XClear(c): 9g6<=55g3", form(mul(9,6), mul(55,3)), "le"),
    ],
    "BoxXY": root1_claims() + [
        ("7<g5", lt(k(7), g(5)), "lt"),
        ("9g4<=7g5 (x4 clear at E)", form(mul(9,4), mul(7,5)), "le"),
        ("topE lo: 31g5<9g6", lt(mul(31,5), mul(9,6)), "lt"),
        ("topE hi: 9g6<33g5", lt(mul(9,6), mul(33,5)), "lt"),
        ("F->A: 7g6<33g4", lt(mul(7,6), mul(33,4)), "lt"),
        ("7g4<9g3 (x3 blocked at A)", lt(mul(7,4), mul(9,3)), "lt"),
        ("g3<g4", lt(g(3), g(4)), "lt"),
        ("x5 blocked at X lo: 15g3<9g5", lt(mul(15,3), mul(9,5)), "lt"),
        ("x5 blocked at X hi: 9g5<17g3", lt(mul(9,5), mul(17,3)), "lt"),
        ("x6 clear at X: 49g3<=9g6", form(mul(49,3), mul(9,6)), "le"),
        ("x6 clear at X: 9g6<=55g3", form(mul(9,6), mul(55,3)), "le"),
        ("Y x0: g5<=17", form(g(5), k(17)), "le"),
        ("Y x0: 17<=7g5", form(k(17), mul(7,5)), "le"),
        ("Y x1: g5<=17g1", form(g(5), mul(17,1)), "le"),
        ("Y x1: 17g1<=7g5", form(mul(17,1), mul(7,5)), "le"),
        ("Y x2: g5<=17g2", form(g(5), mul(17,2)), "le"),
        ("Y x2: 17g2<=7g5", form(mul(17,2), mul(7,5)), "le"),
        ("Y x3: 9g5<=17g3", form(mul(9,5), mul(17,3)), "le"),
        ("Y x3: 17g3<=15g5", form(mul(17,3), mul(15,5)), "le"),
        ("Y x4: 9g5<=17g4", form(mul(9,5), mul(17,4)), "le"),
        ("Y x4: 17g4<=15g5", form(mul(17,4), mul(15,5)), "le"),
        ("Y x6: 57g5<=17g6", form(mul(57,5), mul(17,6)), "le"),
        ("Y x6: 17g6<=63g5", form(mul(17,6), mul(63,5)), "le"),
    ],
}

# Domain-wide constant facts used in the general lemmas (extremes of Root1Domain)
ROOT1 = [(F(2),F(3)),(F(2),F(3)),(F(4),F(5)),(F(5),F(6)),(F(7),F(8)),(F(25),F(26))]
DOMAIN_FACTS = [
    ("A: x3 beats x6, 41g3<=9g6", form(mul(41,3), mul(9,6)), "le"),
    ("A: x5 window [9,15]: 9g4<=9g5", form(mul(9,4), mul(9,5)), "le"),
    ("A: x5 window [9,15]: 9g5<=15g4", form(mul(9,5), mul(15,4)), "le"),
    ("A: x6 z=5 window top: 9g6<=47g4", form(mul(9,6), mul(47,4)), "le"),
    ("A: x1 9g1<=7g4", form(mul(9,1), mul(7,4)), "le"),
    ("E: x3 9g3<=7g5", form(mul(9,3), mul(7,5)), "le"),
    ("F: x3 33g3<=7g6", form(mul(33,3), mul(7,6)), "le"),
    ("G: x3 upper 41g3<9g6", lt(mul(41,3), mul(9,6)), "lt"),
    ("G: x5 9g6<=41g5", form(mul(9,6), mul(41,5)), "le"),
    ("X: x1 9g1<=7g3", form(mul(9,1), mul(7,3)), "le"),
    ("X: x2 9g2<=7g3", form(mul(9,2), mul(7,3)), "le"),
    ("X: x4 9g3<=9g4", form(mul(9,3), mul(9,4)), "le"),
    ("X: x4 9g4<=15g3", form(mul(9,4), mul(15,3)), "le"),
    ("X: x5 z=2 top 9g5<=23g3", form(mul(9,5), mul(23,3)), "le"),
    ("X: x6 z=5 bottom 41g3<=9g6", form(mul(41,3), mul(9,6)), "le"),
    ("X: x6 z=7 top 9g6<=63g3", form(mul(9,6), mul(63,3)), "le"),
]

def check(name, box, claims):
    ok = True
    for label, L, kind in claims:
        s, nonconst = sup(L, box)
        good = (s <= 0) if kind == "le" else (s < 0 or (s == 0 and nonconst))
        print(f"{name:7s} {'PASS' if good else 'FAIL'} sup={s} :: {label}")
        ok = ok and good
    return ok

def main():
    ok = True
    for name, box in BOXES.items():
        ok = check(name, box, CLAIMS[name]) and ok
    # domain facts are claimed on the CLOSED Root1Domain box: weak needs sup<=0,
    # strict needs sup<0 (no open-box allowance)
    for label, L, kind in DOMAIN_FACTS:
        s, _ = sup(L, ROOT1)
        good = (s <= 0) if kind == "le" else (s < 0)
        print(f"Root1   {'PASS' if good else 'FAIL'} sup={s} :: {label}")
        ok = ok and good
    print("ALL PASS" if ok else "SOME FAIL")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
