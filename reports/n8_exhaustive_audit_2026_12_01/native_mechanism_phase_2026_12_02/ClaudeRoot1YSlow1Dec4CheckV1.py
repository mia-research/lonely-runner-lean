#!/usr/bin/env python3
"""ClaudeRoot1YSlow1Dec4CheckV1 -- exact rational rows for the first Y slow
return (Claude, 2026-12-04). Report-only; no vectors, sweeps or populations.
Each row is the scalar inequality a linarith step in PhaseV1 / WGV1 / XFAV1
rests on, at the extreme admitted by the stated hypotheses. Fractions only.

Root1Domain: g0=1, g1,g2 in [2,3], g3 in [4,5], g4 in [5,6], g5 in [7,8],
g6 in [25,26], g1 <= g2 <= g3.
"""
from fractions import Fraction as F

rows = []
def row(name, ok):
    rows.append((name, bool(ok)))

# ---------- entry pruning (ys_entry) ----------
# W with G: 55g3 < 9g6 < 41g4*... route: 385g3 < 63g6 (7*55) and 7g6 < 41g3 -> 63g6 < 369g3
row("W-G excluded: 385 > 369", F(385) > F(369))
# W with F and A-direct: 2695 > 2673
row("W-FA excluded: 2695 > 2673", F(2695) > F(2673))
# X5 with E and A-direct: 735 > 729
row("X5-EA excluded: 735 > 729", F(735) > F(729))

# ---------- 9/g1 (h1: 7g5 < 17g1, g1 <= 3) ----------
g1_min = F(17*0+49, 17)  # g1 > 49/17 from 7*7 < 17 g1
row("g1 > 49/17 (7*g5 >= 49)", F(7*7) / 17 == F(49, 17))
row("x4 at 9/g1 >= 15: 15*g1 <= 45 <= 9*g4", 15*3 <= 9*5)
row("x4 at 9/g1 < 23: 9*g4 <= 54 < 23*49/17", F(54) < 23*F(49, 17))
row("x6 at 9/g1 >= 73: 73*3 = 219 <= 225 = 9*25", 73*3 <= 9*25)
row("x6 at 9/g1 < 87: 234 < 87*49/17", F(234) < 87*F(49, 17))
row("x5 at 9/g1 >= 17: 17*3 <= 9*7", 17*3 <= 9*7)
row("x5 at 9/g1 <= 23: 9*g5 < 9*17g1/7 = 153g1/7 <= 23g1", F(153, 7) <= 23)

# ---------- W (YSW) ----------
row("W: 79*81/385 < 17", F(79*81, 385) < 17)
row("W: 81*729/2695 < 23", F(81*729, 2695) < 23)
row("W: 87*49/9 >= 442", F(87*49, 9) >= 442)
row("W: 17*234/55 < 15*49/9", F(17*234, 55) < F(15*49, 9))

# ---------- G (YSXG) ----------
row("G: 17*39/9 > 73", F(17*39, 9) > 73)
row("G: 17*41/9 < 79", F(17*41, 9) < 79)
row("G: 81*9/39 < 23", F(81*9, 39) < 23)
row("G: 17*41/31 < 23 (F with G: k5)", F(17*41, 31) < 23)
row("G: 81*153/553 < 23", F(81*153, 553) < 23)
row("G: E gives 17g5 < 153g4/7 < 23g4", F(153, 7) < 23)

# ---------- XFA (YSXFA) ----------
# derived
row("e1: 17*33/7 < 81 (17g6 < 81g4 from 7g6 < 33g4)", F(17*33, 7) < 81)
row("e2: 81*9/31 < 25 (81g5 < 25g6 from 31g5 < 9g6)", F(81*9, 31) < 25)
row("e3: 7*175 = 1225 (297g3 > 231g4 > 1225)", 7*175 == 1225 and 33*7 == 231 and 9*33 == 297)
row("e4: 105g3 < 63g5 < 153g1 <= 459", 63*17 == 7*153 and 153*3 == 459)
row("e5: 735g4 < 945g3 < 4131", 105*9 == 945 and 459*9 == 4131)
row("e6: 175 = 7*25 < 33g4", 7*25 == 175)
g3_hi = F(459, 105); g3_lo = F(1225, 297)
g4_hi = F(4131, 735); g4_lo = F(175, 33)
g5_hi = F(51, 7)
g5_lo_F = F(225, 33)
g1_lo_F = 7*g5_lo_F / 17
row("g1 > 7*225/(33*17) from h1 and F", g1_lo_F > F(234, 89))
# 17/g4
row("17/g4 x3: 17*g3_hi < 15*g4_lo", 17*g3_hi < 15*g4_lo)
row("17/g4 x5 upper: 17*g5_hi < 25*g4_lo", 17*g5_hi < 25*g4_lo)
row("17/g4 x5 z=2 lower: g4 <= 6 < 7 <= g5", 6 < 7)
row("17/g4 x6 lower: 73*g4_hi <= 17*25", 73*g4_hi <= 17*25)
row("17/g4 fwd81: 9*81 = 729, 17*81 = 1377, 1377/153 = 9", 1377 == 153*9)
# 81/g6
row("81/g6 x1/x2: 81*3 <= 15*25", 81*3 <= 15*25)
row("81/g6 x3: 81*g3_hi <= 15*25", 81*g3_hi <= 15*25)
row("81/g6 x4 upper: 81*g4_hi <= 23*25", 81*g4_hi <= 23*25)
row("81/g6 x5 z=2: 17*26 <= 81*7", 17*26 <= 81*7)
# 25/g5
row("25/g5 x1: 17/7 < 25/9", F(17, 7) < F(25, 9))
row("25/g5 x3 upper: 25/15 = 15/9 (25g3 < 15g5 from 15g3 < 9g5)", F(25, 15) == F(15, 9))
row("25/g5 x4 lower: 17*g5_hi <= 25*g4_lo", 17*g5_hi <= 25*g4_lo)
row("25/g5 x4 upper: 25*6 <= 23*7", 25*6 <= 23*7)
row("25/g5 x6 z=11 upper: 25*33/9 < 95", F(25*33, 9) < 95)
# 89/g6
row("89/g6 x1: 9*26 <= 89*g1_lo_F", 9*26 <= 89*g1_lo_F)
row("89/g6 x4 upper: 89*g4_hi <= 23*25", 89*g4_hi <= 23*25)
row("89/g6 x5 upper: 89*g5_hi <= 31*25", 89*g5_hi <= 31*25)
row("89/g6 x3 upper: 89*225/1305 < 17", F(89*225, 1305) < 17)
row("89/g6 x3 z=1 lower: 9*26 <= 89*4", 9*26 <= 89*4)
# 17/g3
row("17/g3 x1: 9*g3_hi <= 17*g1_lo_F", 9*g3_hi <= 17*g1_lo_F)
row("17/g3 x1 upper: 17*3 <= 15*4", 17*3 <= 15*4)
row("17/g3 x4 upper: 17*9/7 <= 23", F(17*9, 7) <= 23)
row("17/g3 x5 lower: 25 <= 17*15/9", 25 <= F(17*15, 9))
row("17/g3 x5 upper: 17*g5_hi <= 31*g3_lo", 17*g5_hi <= 31*g3_lo)
row("17/g3 x6 lower: 97 <= 17*1305/225", 97 <= F(17*1305, 225))
row("17/g3 x6 upper: 17*89/15 <= 103", F(17*89, 15) <= 103)
# ordering of candidates
row("V1 on F: 17/g4 <= 81/g6 (e1)", F(17*33, 7) < 81)
row("17/g4: 81/g6 <= 25/g5 (e2)", F(81*9, 31) < 25)

bad = [n for n, ok in rows if not ok]
for n, ok in rows:
    print(("PASS " if ok else "FAIL ") + n)
print(f"{len(rows)} rows, {len(bad)} fail")
raise SystemExit(1 if bad else 0)
