import Fresh.X24ParamsCore

/-!
# X24 split pilot: per-root subdivision coverings for the split tranche

Pilot for the X24 split tranche (the 36,779 slot roots with no tier-1 row).
The plane census `x24_split_planes_v1.py` shows every split root straddles a
25-anchored comb plane, but the D = 1 SIDES carry no side-window certificate
(`x24_side_pilot_gen_v1.py`, soundness-fixed: 0 of 601 roots two-sided — the
pinch window `X = 25/rho7` leaves reading rho6 in a zone off the plane).  The
honest architecture is SUBDIVISION: each pilot root here subdivides into 64
sorted D = 2 child cells, EACH certified as an exact uniform-lap row (verified
data-side: pieces cover their origin cells exactly; no stuck nodes).  Each
child is an `X24Row` with its `rowOKB` decided by the kernel; the per-root
totality composes the 64-way right-nested piece-face disjunction (the landed
tranche hypothesis shape: the covering claim stays data-side, rule 7(b)) with
`Fresh.X24Tranche.x24row_cert` into the hX24 slot's first disjunct
`BandCertData5T g`.  The grand split file is this architecture scaled to the
36,779 roots (the rows then compress to `X24Params` range records).  Nothing
existing is edited.
-/

namespace Fresh.X24SplitPilot

open Fresh.BandNoCarve Fresh.X24Tranche

set_option maxRecDepth 100000 in
/-- Split root 1: cells rho2..rho7 = [1, 1, 3, 5, 21, 23] at D = 1; 64 certified D = 2 child
cells (rows). -/
noncomputable def b01Lo : Fin 7 → ℝ := ![1, (1:ℝ)/1, (1:ℝ)/1, (3:ℝ)/1, (5:ℝ)/1, (21:ℝ)/1, (23:ℝ)/1]
noncomputable def b01Hi : Fin 7 → ℝ := ![1, (2:ℝ)/1, (2:ℝ)/1, (4:ℝ)/1, (6:ℝ)/1, (22:ℝ)/1, (24:ℝ)/1]
def b01_p01 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 6, k4 := 10, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p01 : rowOKB b01_p01 = true := by decide
def b01_p02 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 6, k4 := 10, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p02 : rowOKB b01_p02 = true := by decide
def b01_p03 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 6, k4 := 10, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p03 : rowOKB b01_p03 = true := by decide
def b01_p04 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 6, k4 := 10, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p04 : rowOKB b01_p04 = true := by decide
def b01_p05 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 7, k4 := 10, k5 := 42, k6 := 46, pN := 11, pD := 3, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p05 : rowOKB b01_p05 = true := by decide
def b01_p06 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 7, k4 := 10, k5 := 42, k6 := 46, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b01_p06 : rowOKB b01_p06 = true := by decide
def b01_p07 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 7, k4 := 10, k5 := 42, k6 := 46, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b01_p07 : rowOKB b01_p07 = true := by decide
def b01_p08 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 7, k4 := 10, k5 := 42, k6 := 46, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b01_p08 : rowOKB b01_p08 = true := by decide
def b01_p09 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 6, k4 := 11, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p09 : rowOKB b01_p09 = true := by decide
def b01_p10 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 6, k4 := 11, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p10 : rowOKB b01_p10 = true := by decide
def b01_p11 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 6, k4 := 11, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p11 : rowOKB b01_p11 = true := by decide
def b01_p12 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 6, k4 := 11, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p12 : rowOKB b01_p12 = true := by decide
def b01_p13 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 7, k4 := 11, k5 := 42, k6 := 46, pN := 11, pD := 3, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p13 : rowOKB b01_p13 = true := by decide
def b01_p14 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 7, k4 := 11, k5 := 42, k6 := 46, pN := 13, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 8, j6 := 9 }
theorem rowOK_b01_p14 : rowOKB b01_p14 = true := by decide
def b01_p15 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 7, k4 := 11, k5 := 42, k6 := 46, pN := 13, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 8, j6 := 9 }
theorem rowOK_b01_p15 : rowOKB b01_p15 = true := by decide
def b01_p16 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 7, k4 := 11, k5 := 42, k6 := 46, pN := 13, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 8, j6 := 9 }
theorem rowOK_b01_p16 : rowOKB b01_p16 = true := by decide
def b01_p17 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 6, k4 := 10, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p17 : rowOKB b01_p17 = true := by decide
def b01_p18 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 6, k4 := 10, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p18 : rowOKB b01_p18 = true := by decide
def b01_p19 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 6, k4 := 10, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p19 : rowOKB b01_p19 = true := by decide
def b01_p20 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 6, k4 := 10, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p20 : rowOKB b01_p20 = true := by decide
def b01_p21 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 7, k4 := 10, k5 := 43, k6 := 46, pN := 8, pD := 3, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 1, j5 := 7, j6 := 7 }
theorem rowOK_b01_p21 : rowOKB b01_p21 = true := by decide
def b01_p22 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 7, k4 := 10, k5 := 43, k6 := 46, pN := 8, pD := 3, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 1, j5 := 7, j6 := 7 }
theorem rowOK_b01_p22 : rowOKB b01_p22 = true := by decide
def b01_p23 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 7, k4 := 10, k5 := 43, k6 := 46, pN := 8, pD := 3, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 1, j5 := 7, j6 := 7 }
theorem rowOK_b01_p23 : rowOKB b01_p23 = true := by decide
def b01_p24 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 7, k4 := 10, k5 := 43, k6 := 46, pN := 8, pD := 3, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 1, j5 := 7, j6 := 7 }
theorem rowOK_b01_p24 : rowOKB b01_p24 = true := by decide
def b01_p25 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 6, k4 := 11, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p25 : rowOKB b01_p25 = true := by decide
def b01_p26 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 6, k4 := 11, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p26 : rowOKB b01_p26 = true := by decide
def b01_p27 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 6, k4 := 11, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p27 : rowOKB b01_p27 = true := by decide
def b01_p28 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 6, k4 := 11, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b01_p28 : rowOKB b01_p28 = true := by decide
def b01_p29 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 7, k4 := 11, k5 := 43, k6 := 46, pN := 16, pD := 5, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 8, j6 := 9 }
theorem rowOK_b01_p29 : rowOKB b01_p29 = true := by decide
def b01_p30 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 7, k4 := 11, k5 := 43, k6 := 46, pN := 16, pD := 5, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 8, j6 := 9 }
theorem rowOK_b01_p30 : rowOKB b01_p30 = true := by decide
def b01_p31 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 7, k4 := 11, k5 := 43, k6 := 46, pN := 16, pD := 5, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 8, j6 := 9 }
theorem rowOK_b01_p31 : rowOKB b01_p31 = true := by decide
def b01_p32 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 7, k4 := 11, k5 := 43, k6 := 46, pN := 16, pD := 5, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 8, j6 := 9 }
theorem rowOK_b01_p32 : rowOKB b01_p32 = true := by decide
def b01_p33 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 6, k4 := 10, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p33 : rowOKB b01_p33 = true := by decide
def b01_p34 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 6, k4 := 10, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p34 : rowOKB b01_p34 = true := by decide
def b01_p35 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 6, k4 := 10, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p35 : rowOKB b01_p35 = true := by decide
def b01_p36 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 6, k4 := 10, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p36 : rowOKB b01_p36 = true := by decide
def b01_p37 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 7, k4 := 10, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p37 : rowOKB b01_p37 = true := by decide
def b01_p38 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 7, k4 := 10, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p38 : rowOKB b01_p38 = true := by decide
def b01_p39 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 7, k4 := 10, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p39 : rowOKB b01_p39 = true := by decide
def b01_p40 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 7, k4 := 10, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p40 : rowOKB b01_p40 = true := by decide
def b01_p41 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 6, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p41 : rowOKB b01_p41 = true := by decide
def b01_p42 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 6, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p42 : rowOKB b01_p42 = true := by decide
def b01_p43 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 6, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p43 : rowOKB b01_p43 = true := by decide
def b01_p44 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 6, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p44 : rowOKB b01_p44 = true := by decide
def b01_p45 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 7, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p45 : rowOKB b01_p45 = true := by decide
def b01_p46 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 7, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p46 : rowOKB b01_p46 = true := by decide
def b01_p47 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 7, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p47 : rowOKB b01_p47 = true := by decide
def b01_p48 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 7, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p48 : rowOKB b01_p48 = true := by decide
def b01_p49 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 6, k4 := 10, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p49 : rowOKB b01_p49 = true := by decide
def b01_p50 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 6, k4 := 10, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p50 : rowOKB b01_p50 = true := by decide
def b01_p51 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 6, k4 := 10, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p51 : rowOKB b01_p51 = true := by decide
def b01_p52 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 6, k4 := 10, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p52 : rowOKB b01_p52 = true := by decide
def b01_p53 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 7, k4 := 10, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p53 : rowOKB b01_p53 = true := by decide
def b01_p54 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 7, k4 := 10, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p54 : rowOKB b01_p54 = true := by decide
def b01_p55 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 7, k4 := 10, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p55 : rowOKB b01_p55 = true := by decide
def b01_p56 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 7, k4 := 10, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p56 : rowOKB b01_p56 = true := by decide
def b01_p57 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 6, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p57 : rowOKB b01_p57 = true := by decide
def b01_p58 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 6, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p58 : rowOKB b01_p58 = true := by decide
def b01_p59 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 6, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p59 : rowOKB b01_p59 = true := by decide
def b01_p60 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 6, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p60 : rowOKB b01_p60 = true := by decide
def b01_p61 : X24Row := { D := 2, k1 := 2, k2 := 2, k3 := 7, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p61 : rowOKB b01_p61 = true := by decide
def b01_p62 : X24Row := { D := 2, k1 := 3, k2 := 2, k3 := 7, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p62 : rowOKB b01_p62 = true := by decide
def b01_p63 : X24Row := { D := 2, k1 := 2, k2 := 3, k3 := 7, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p63 : rowOKB b01_p63 = true := by decide
def b01_p64 : X24Row := { D := 2, k1 := 3, k2 := 3, k3 := 7, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 2, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b01_p64 : rowOKB b01_p64 = true := by decide
/-- The per-root totality: a tuple in any child's faces carries
`BandCertData5T`. -/
theorem splitCover_b01 (g : Fin 7 → ℝ)
    (hmem : (∀ i, rowLo b01_p01 i ≤ g i ∧ g i ≤ rowHi b01_p01 i) ∨ (∀ i, rowLo b01_p02 i ≤ g i ∧ g i ≤ rowHi b01_p02 i) ∨ (∀ i, rowLo b01_p03 i ≤ g i ∧ g i ≤ rowHi b01_p03 i) ∨ (∀ i, rowLo b01_p04 i ≤ g i ∧ g i ≤ rowHi b01_p04 i) ∨ (∀ i, rowLo b01_p05 i ≤ g i ∧ g i ≤ rowHi b01_p05 i) ∨ (∀ i, rowLo b01_p06 i ≤ g i ∧ g i ≤ rowHi b01_p06 i) ∨ (∀ i, rowLo b01_p07 i ≤ g i ∧ g i ≤ rowHi b01_p07 i) ∨ (∀ i, rowLo b01_p08 i ≤ g i ∧ g i ≤ rowHi b01_p08 i) ∨ (∀ i, rowLo b01_p09 i ≤ g i ∧ g i ≤ rowHi b01_p09 i) ∨ (∀ i, rowLo b01_p10 i ≤ g i ∧ g i ≤ rowHi b01_p10 i) ∨ (∀ i, rowLo b01_p11 i ≤ g i ∧ g i ≤ rowHi b01_p11 i) ∨ (∀ i, rowLo b01_p12 i ≤ g i ∧ g i ≤ rowHi b01_p12 i) ∨ (∀ i, rowLo b01_p13 i ≤ g i ∧ g i ≤ rowHi b01_p13 i) ∨ (∀ i, rowLo b01_p14 i ≤ g i ∧ g i ≤ rowHi b01_p14 i) ∨ (∀ i, rowLo b01_p15 i ≤ g i ∧ g i ≤ rowHi b01_p15 i) ∨ (∀ i, rowLo b01_p16 i ≤ g i ∧ g i ≤ rowHi b01_p16 i) ∨ (∀ i, rowLo b01_p17 i ≤ g i ∧ g i ≤ rowHi b01_p17 i) ∨ (∀ i, rowLo b01_p18 i ≤ g i ∧ g i ≤ rowHi b01_p18 i) ∨ (∀ i, rowLo b01_p19 i ≤ g i ∧ g i ≤ rowHi b01_p19 i) ∨ (∀ i, rowLo b01_p20 i ≤ g i ∧ g i ≤ rowHi b01_p20 i) ∨ (∀ i, rowLo b01_p21 i ≤ g i ∧ g i ≤ rowHi b01_p21 i) ∨ (∀ i, rowLo b01_p22 i ≤ g i ∧ g i ≤ rowHi b01_p22 i) ∨ (∀ i, rowLo b01_p23 i ≤ g i ∧ g i ≤ rowHi b01_p23 i) ∨ (∀ i, rowLo b01_p24 i ≤ g i ∧ g i ≤ rowHi b01_p24 i) ∨ (∀ i, rowLo b01_p25 i ≤ g i ∧ g i ≤ rowHi b01_p25 i) ∨ (∀ i, rowLo b01_p26 i ≤ g i ∧ g i ≤ rowHi b01_p26 i) ∨ (∀ i, rowLo b01_p27 i ≤ g i ∧ g i ≤ rowHi b01_p27 i) ∨ (∀ i, rowLo b01_p28 i ≤ g i ∧ g i ≤ rowHi b01_p28 i) ∨ (∀ i, rowLo b01_p29 i ≤ g i ∧ g i ≤ rowHi b01_p29 i) ∨ (∀ i, rowLo b01_p30 i ≤ g i ∧ g i ≤ rowHi b01_p30 i) ∨ (∀ i, rowLo b01_p31 i ≤ g i ∧ g i ≤ rowHi b01_p31 i) ∨ (∀ i, rowLo b01_p32 i ≤ g i ∧ g i ≤ rowHi b01_p32 i) ∨ (∀ i, rowLo b01_p33 i ≤ g i ∧ g i ≤ rowHi b01_p33 i) ∨ (∀ i, rowLo b01_p34 i ≤ g i ∧ g i ≤ rowHi b01_p34 i) ∨ (∀ i, rowLo b01_p35 i ≤ g i ∧ g i ≤ rowHi b01_p35 i) ∨ (∀ i, rowLo b01_p36 i ≤ g i ∧ g i ≤ rowHi b01_p36 i) ∨ (∀ i, rowLo b01_p37 i ≤ g i ∧ g i ≤ rowHi b01_p37 i) ∨ (∀ i, rowLo b01_p38 i ≤ g i ∧ g i ≤ rowHi b01_p38 i) ∨ (∀ i, rowLo b01_p39 i ≤ g i ∧ g i ≤ rowHi b01_p39 i) ∨ (∀ i, rowLo b01_p40 i ≤ g i ∧ g i ≤ rowHi b01_p40 i) ∨ (∀ i, rowLo b01_p41 i ≤ g i ∧ g i ≤ rowHi b01_p41 i) ∨ (∀ i, rowLo b01_p42 i ≤ g i ∧ g i ≤ rowHi b01_p42 i) ∨ (∀ i, rowLo b01_p43 i ≤ g i ∧ g i ≤ rowHi b01_p43 i) ∨ (∀ i, rowLo b01_p44 i ≤ g i ∧ g i ≤ rowHi b01_p44 i) ∨ (∀ i, rowLo b01_p45 i ≤ g i ∧ g i ≤ rowHi b01_p45 i) ∨ (∀ i, rowLo b01_p46 i ≤ g i ∧ g i ≤ rowHi b01_p46 i) ∨ (∀ i, rowLo b01_p47 i ≤ g i ∧ g i ≤ rowHi b01_p47 i) ∨ (∀ i, rowLo b01_p48 i ≤ g i ∧ g i ≤ rowHi b01_p48 i) ∨ (∀ i, rowLo b01_p49 i ≤ g i ∧ g i ≤ rowHi b01_p49 i) ∨ (∀ i, rowLo b01_p50 i ≤ g i ∧ g i ≤ rowHi b01_p50 i) ∨ (∀ i, rowLo b01_p51 i ≤ g i ∧ g i ≤ rowHi b01_p51 i) ∨ (∀ i, rowLo b01_p52 i ≤ g i ∧ g i ≤ rowHi b01_p52 i) ∨ (∀ i, rowLo b01_p53 i ≤ g i ∧ g i ≤ rowHi b01_p53 i) ∨ (∀ i, rowLo b01_p54 i ≤ g i ∧ g i ≤ rowHi b01_p54 i) ∨ (∀ i, rowLo b01_p55 i ≤ g i ∧ g i ≤ rowHi b01_p55 i) ∨ (∀ i, rowLo b01_p56 i ≤ g i ∧ g i ≤ rowHi b01_p56 i) ∨ (∀ i, rowLo b01_p57 i ≤ g i ∧ g i ≤ rowHi b01_p57 i) ∨ (∀ i, rowLo b01_p58 i ≤ g i ∧ g i ≤ rowHi b01_p58 i) ∨ (∀ i, rowLo b01_p59 i ≤ g i ∧ g i ≤ rowHi b01_p59 i) ∨ (∀ i, rowLo b01_p60 i ≤ g i ∧ g i ≤ rowHi b01_p60 i) ∨ (∀ i, rowLo b01_p61 i ≤ g i ∧ g i ≤ rowHi b01_p61 i) ∨ (∀ i, rowLo b01_p62 i ≤ g i ∧ g i ≤ rowHi b01_p62 i) ∨ (∀ i, rowLo b01_p63 i ≤ g i ∧ g i ≤ rowHi b01_p63 i) ∨ (∀ i, rowLo b01_p64 i ≤ g i ∧ g i ≤ rowHi b01_p64 i)) :
    Fresh.BandNoCarve.BandCertData5T g := by
  rcases hmem with h01 | h02 | h03 | h04 | h05 | h06 | h07 | h08 | h09 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48 | h49 | h50 | h51 | h52 | h53 | h54 | h55 | h56 | h57 | h58 | h59 | h60 | h61 | h62 | h63 | h64
  · exact x24row_cert b01_p01 ((rowOKB_iff b01_p01).mp rowOK_b01_p01) h01
  · exact x24row_cert b01_p02 ((rowOKB_iff b01_p02).mp rowOK_b01_p02) h02
  · exact x24row_cert b01_p03 ((rowOKB_iff b01_p03).mp rowOK_b01_p03) h03
  · exact x24row_cert b01_p04 ((rowOKB_iff b01_p04).mp rowOK_b01_p04) h04
  · exact x24row_cert b01_p05 ((rowOKB_iff b01_p05).mp rowOK_b01_p05) h05
  · exact x24row_cert b01_p06 ((rowOKB_iff b01_p06).mp rowOK_b01_p06) h06
  · exact x24row_cert b01_p07 ((rowOKB_iff b01_p07).mp rowOK_b01_p07) h07
  · exact x24row_cert b01_p08 ((rowOKB_iff b01_p08).mp rowOK_b01_p08) h08
  · exact x24row_cert b01_p09 ((rowOKB_iff b01_p09).mp rowOK_b01_p09) h09
  · exact x24row_cert b01_p10 ((rowOKB_iff b01_p10).mp rowOK_b01_p10) h10
  · exact x24row_cert b01_p11 ((rowOKB_iff b01_p11).mp rowOK_b01_p11) h11
  · exact x24row_cert b01_p12 ((rowOKB_iff b01_p12).mp rowOK_b01_p12) h12
  · exact x24row_cert b01_p13 ((rowOKB_iff b01_p13).mp rowOK_b01_p13) h13
  · exact x24row_cert b01_p14 ((rowOKB_iff b01_p14).mp rowOK_b01_p14) h14
  · exact x24row_cert b01_p15 ((rowOKB_iff b01_p15).mp rowOK_b01_p15) h15
  · exact x24row_cert b01_p16 ((rowOKB_iff b01_p16).mp rowOK_b01_p16) h16
  · exact x24row_cert b01_p17 ((rowOKB_iff b01_p17).mp rowOK_b01_p17) h17
  · exact x24row_cert b01_p18 ((rowOKB_iff b01_p18).mp rowOK_b01_p18) h18
  · exact x24row_cert b01_p19 ((rowOKB_iff b01_p19).mp rowOK_b01_p19) h19
  · exact x24row_cert b01_p20 ((rowOKB_iff b01_p20).mp rowOK_b01_p20) h20
  · exact x24row_cert b01_p21 ((rowOKB_iff b01_p21).mp rowOK_b01_p21) h21
  · exact x24row_cert b01_p22 ((rowOKB_iff b01_p22).mp rowOK_b01_p22) h22
  · exact x24row_cert b01_p23 ((rowOKB_iff b01_p23).mp rowOK_b01_p23) h23
  · exact x24row_cert b01_p24 ((rowOKB_iff b01_p24).mp rowOK_b01_p24) h24
  · exact x24row_cert b01_p25 ((rowOKB_iff b01_p25).mp rowOK_b01_p25) h25
  · exact x24row_cert b01_p26 ((rowOKB_iff b01_p26).mp rowOK_b01_p26) h26
  · exact x24row_cert b01_p27 ((rowOKB_iff b01_p27).mp rowOK_b01_p27) h27
  · exact x24row_cert b01_p28 ((rowOKB_iff b01_p28).mp rowOK_b01_p28) h28
  · exact x24row_cert b01_p29 ((rowOKB_iff b01_p29).mp rowOK_b01_p29) h29
  · exact x24row_cert b01_p30 ((rowOKB_iff b01_p30).mp rowOK_b01_p30) h30
  · exact x24row_cert b01_p31 ((rowOKB_iff b01_p31).mp rowOK_b01_p31) h31
  · exact x24row_cert b01_p32 ((rowOKB_iff b01_p32).mp rowOK_b01_p32) h32
  · exact x24row_cert b01_p33 ((rowOKB_iff b01_p33).mp rowOK_b01_p33) h33
  · exact x24row_cert b01_p34 ((rowOKB_iff b01_p34).mp rowOK_b01_p34) h34
  · exact x24row_cert b01_p35 ((rowOKB_iff b01_p35).mp rowOK_b01_p35) h35
  · exact x24row_cert b01_p36 ((rowOKB_iff b01_p36).mp rowOK_b01_p36) h36
  · exact x24row_cert b01_p37 ((rowOKB_iff b01_p37).mp rowOK_b01_p37) h37
  · exact x24row_cert b01_p38 ((rowOKB_iff b01_p38).mp rowOK_b01_p38) h38
  · exact x24row_cert b01_p39 ((rowOKB_iff b01_p39).mp rowOK_b01_p39) h39
  · exact x24row_cert b01_p40 ((rowOKB_iff b01_p40).mp rowOK_b01_p40) h40
  · exact x24row_cert b01_p41 ((rowOKB_iff b01_p41).mp rowOK_b01_p41) h41
  · exact x24row_cert b01_p42 ((rowOKB_iff b01_p42).mp rowOK_b01_p42) h42
  · exact x24row_cert b01_p43 ((rowOKB_iff b01_p43).mp rowOK_b01_p43) h43
  · exact x24row_cert b01_p44 ((rowOKB_iff b01_p44).mp rowOK_b01_p44) h44
  · exact x24row_cert b01_p45 ((rowOKB_iff b01_p45).mp rowOK_b01_p45) h45
  · exact x24row_cert b01_p46 ((rowOKB_iff b01_p46).mp rowOK_b01_p46) h46
  · exact x24row_cert b01_p47 ((rowOKB_iff b01_p47).mp rowOK_b01_p47) h47
  · exact x24row_cert b01_p48 ((rowOKB_iff b01_p48).mp rowOK_b01_p48) h48
  · exact x24row_cert b01_p49 ((rowOKB_iff b01_p49).mp rowOK_b01_p49) h49
  · exact x24row_cert b01_p50 ((rowOKB_iff b01_p50).mp rowOK_b01_p50) h50
  · exact x24row_cert b01_p51 ((rowOKB_iff b01_p51).mp rowOK_b01_p51) h51
  · exact x24row_cert b01_p52 ((rowOKB_iff b01_p52).mp rowOK_b01_p52) h52
  · exact x24row_cert b01_p53 ((rowOKB_iff b01_p53).mp rowOK_b01_p53) h53
  · exact x24row_cert b01_p54 ((rowOKB_iff b01_p54).mp rowOK_b01_p54) h54
  · exact x24row_cert b01_p55 ((rowOKB_iff b01_p55).mp rowOK_b01_p55) h55
  · exact x24row_cert b01_p56 ((rowOKB_iff b01_p56).mp rowOK_b01_p56) h56
  · exact x24row_cert b01_p57 ((rowOKB_iff b01_p57).mp rowOK_b01_p57) h57
  · exact x24row_cert b01_p58 ((rowOKB_iff b01_p58).mp rowOK_b01_p58) h58
  · exact x24row_cert b01_p59 ((rowOKB_iff b01_p59).mp rowOK_b01_p59) h59
  · exact x24row_cert b01_p60 ((rowOKB_iff b01_p60).mp rowOK_b01_p60) h60
  · exact x24row_cert b01_p61 ((rowOKB_iff b01_p61).mp rowOK_b01_p61) h61
  · exact x24row_cert b01_p62 ((rowOKB_iff b01_p62).mp rowOK_b01_p62) h62
  · exact x24row_cert b01_p63 ((rowOKB_iff b01_p63).mp rowOK_b01_p63) h63
  · exact x24row_cert b01_p64 ((rowOKB_iff b01_p64).mp rowOK_b01_p64) h64

#print axioms splitCover_b01

/-- Split root 2: cells rho2..rho7 = [1, 2, 3, 5, 21, 23] at D = 1; 64 certified D = 2 child
cells (rows). -/
noncomputable def b02Lo : Fin 7 → ℝ := ![1, (1:ℝ)/1, (2:ℝ)/1, (3:ℝ)/1, (5:ℝ)/1, (21:ℝ)/1, (23:ℝ)/1]
noncomputable def b02Hi : Fin 7 → ℝ := ![1, (2:ℝ)/1, (3:ℝ)/1, (4:ℝ)/1, (6:ℝ)/1, (22:ℝ)/1, (24:ℝ)/1]
def b02_p01 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 6, k4 := 10, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p01 : rowOKB b02_p01 = true := by decide
def b02_p02 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 6, k4 := 10, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p02 : rowOKB b02_p02 = true := by decide
def b02_p03 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 6, k4 := 10, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p03 : rowOKB b02_p03 = true := by decide
def b02_p04 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 6, k4 := 10, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p04 : rowOKB b02_p04 = true := by decide
def b02_p05 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 7, k4 := 10, k5 := 42, k6 := 46, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p05 : rowOKB b02_p05 = true := by decide
def b02_p06 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 7, k4 := 10, k5 := 42, k6 := 46, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p06 : rowOKB b02_p06 = true := by decide
def b02_p07 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 7, k4 := 10, k5 := 42, k6 := 46, pN := 11, pD := 3, kind := 0, j1 := 0, j2 := 1, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b02_p07 : rowOKB b02_p07 = true := by decide
def b02_p08 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 7, k4 := 10, k5 := 42, k6 := 46, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p08 : rowOKB b02_p08 = true := by decide
def b02_p09 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 6, k4 := 11, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p09 : rowOKB b02_p09 = true := by decide
def b02_p10 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 6, k4 := 11, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p10 : rowOKB b02_p10 = true := by decide
def b02_p11 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 6, k4 := 11, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p11 : rowOKB b02_p11 = true := by decide
def b02_p12 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 6, k4 := 11, k5 := 42, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p12 : rowOKB b02_p12 = true := by decide
def b02_p13 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 7, k4 := 11, k5 := 42, k6 := 46, pN := 18, pD := 11, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 4 }
theorem rowOK_b02_p13 : rowOKB b02_p13 = true := by decide
def b02_p14 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 7, k4 := 11, k5 := 42, k6 := 46, pN := 18, pD := 11, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 4 }
theorem rowOK_b02_p14 : rowOKB b02_p14 = true := by decide
def b02_p15 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 7, k4 := 11, k5 := 42, k6 := 46, pN := 11, pD := 3, kind := 0, j1 := 0, j2 := 1, j3 := 1, j4 := 2, j5 := 9, j6 := 10 }
theorem rowOK_b02_p15 : rowOKB b02_p15 = true := by decide
def b02_p16 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 7, k4 := 11, k5 := 42, k6 := 46, pN := 18, pD := 11, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 4 }
theorem rowOK_b02_p16 : rowOKB b02_p16 = true := by decide
def b02_p17 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 6, k4 := 10, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p17 : rowOKB b02_p17 = true := by decide
def b02_p18 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 6, k4 := 10, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p18 : rowOKB b02_p18 = true := by decide
def b02_p19 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 6, k4 := 10, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p19 : rowOKB b02_p19 = true := by decide
def b02_p20 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 6, k4 := 10, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p20 : rowOKB b02_p20 = true := by decide
def b02_p21 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 7, k4 := 10, k5 := 43, k6 := 46, pN := 8, pD := 3, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 1, j5 := 7, j6 := 7 }
theorem rowOK_b02_p21 : rowOKB b02_p21 = true := by decide
def b02_p22 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 7, k4 := 10, k5 := 43, k6 := 46, pN := 8, pD := 3, kind := 0, j1 := 0, j2 := 0, j3 := 1, j4 := 1, j5 := 7, j6 := 7 }
theorem rowOK_b02_p22 : rowOKB b02_p22 = true := by decide
def b02_p23 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 7, k4 := 10, k5 := 43, k6 := 46, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p23 : rowOKB b02_p23 = true := by decide
def b02_p24 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 7, k4 := 10, k5 := 43, k6 := 46, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p24 : rowOKB b02_p24 = true := by decide
def b02_p25 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 6, k4 := 11, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p25 : rowOKB b02_p25 = true := by decide
def b02_p26 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 6, k4 := 11, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p26 : rowOKB b02_p26 = true := by decide
def b02_p27 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 6, k4 := 11, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p27 : rowOKB b02_p27 = true := by decide
def b02_p28 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 6, k4 := 11, k5 := 43, k6 := 46, pN := 2, pD := 1, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 5, j6 := 5 }
theorem rowOK_b02_p28 : rowOKB b02_p28 = true := by decide
def b02_p29 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 7, k4 := 11, k5 := 43, k6 := 46, pN := 7, pD := 6, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p29 : rowOKB b02_p29 = true := by decide
def b02_p30 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 7, k4 := 11, k5 := 43, k6 := 46, pN := 7, pD := 6, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p30 : rowOKB b02_p30 = true := by decide
def b02_p31 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 7, k4 := 11, k5 := 43, k6 := 46, pN := 7, pD := 6, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p31 : rowOKB b02_p31 = true := by decide
def b02_p32 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 7, k4 := 11, k5 := 43, k6 := 46, pN := 7, pD := 6, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p32 : rowOKB b02_p32 = true := by decide
def b02_p33 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 6, k4 := 10, k5 := 42, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p33 : rowOKB b02_p33 = true := by decide
def b02_p34 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 6, k4 := 10, k5 := 42, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p34 : rowOKB b02_p34 = true := by decide
def b02_p35 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 6, k4 := 10, k5 := 42, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p35 : rowOKB b02_p35 = true := by decide
def b02_p36 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 6, k4 := 10, k5 := 42, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p36 : rowOKB b02_p36 = true := by decide
def b02_p37 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 7, k4 := 10, k5 := 42, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p37 : rowOKB b02_p37 = true := by decide
def b02_p38 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 7, k4 := 10, k5 := 42, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p38 : rowOKB b02_p38 = true := by decide
def b02_p39 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 7, k4 := 10, k5 := 42, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p39 : rowOKB b02_p39 = true := by decide
def b02_p40 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 7, k4 := 10, k5 := 42, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p40 : rowOKB b02_p40 = true := by decide
def b02_p41 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 6, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p41 : rowOKB b02_p41 = true := by decide
def b02_p42 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 6, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p42 : rowOKB b02_p42 = true := by decide
def b02_p43 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 6, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p43 : rowOKB b02_p43 = true := by decide
def b02_p44 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 6, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p44 : rowOKB b02_p44 = true := by decide
def b02_p45 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 7, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p45 : rowOKB b02_p45 = true := by decide
def b02_p46 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 7, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p46 : rowOKB b02_p46 = true := by decide
def b02_p47 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 7, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p47 : rowOKB b02_p47 = true := by decide
def b02_p48 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 7, k4 := 11, k5 := 42, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p48 : rowOKB b02_p48 = true := by decide
def b02_p49 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 6, k4 := 10, k5 := 43, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p49 : rowOKB b02_p49 = true := by decide
def b02_p50 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 6, k4 := 10, k5 := 43, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p50 : rowOKB b02_p50 = true := by decide
def b02_p51 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 6, k4 := 10, k5 := 43, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p51 : rowOKB b02_p51 = true := by decide
def b02_p52 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 6, k4 := 10, k5 := 43, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p52 : rowOKB b02_p52 = true := by decide
def b02_p53 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 7, k4 := 10, k5 := 43, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p53 : rowOKB b02_p53 = true := by decide
def b02_p54 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 7, k4 := 10, k5 := 43, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p54 : rowOKB b02_p54 = true := by decide
def b02_p55 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 7, k4 := 10, k5 := 43, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p55 : rowOKB b02_p55 = true := by decide
def b02_p56 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 7, k4 := 10, k5 := 43, k6 := 47, pN := 5, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 0, j5 := 3, j6 := 3 }
theorem rowOK_b02_p56 : rowOKB b02_p56 = true := by decide
def b02_p57 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 6, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p57 : rowOKB b02_p57 = true := by decide
def b02_p58 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 6, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p58 : rowOKB b02_p58 = true := by decide
def b02_p59 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 6, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p59 : rowOKB b02_p59 = true := by decide
def b02_p60 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 6, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p60 : rowOKB b02_p60 = true := by decide
def b02_p61 : X24Row := { D := 2, k1 := 2, k2 := 4, k3 := 7, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p61 : rowOKB b02_p61 = true := by decide
def b02_p62 : X24Row := { D := 2, k1 := 3, k2 := 4, k3 := 7, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p62 : rowOKB b02_p62 = true := by decide
def b02_p63 : X24Row := { D := 2, k1 := 2, k2 := 5, k3 := 7, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p63 : rowOKB b02_p63 = true := by decide
def b02_p64 : X24Row := { D := 2, k1 := 3, k2 := 5, k3 := 7, k4 := 11, k5 := 43, k6 := 47, pN := 7, pD := 4, kind := 0, j1 := 0, j2 := 0, j3 := 0, j4 := 1, j5 := 4, j6 := 5 }
theorem rowOK_b02_p64 : rowOKB b02_p64 = true := by decide
/-- The per-root totality: a tuple in any child's faces carries
`BandCertData5T`. -/
theorem splitCover_b02 (g : Fin 7 → ℝ)
    (hmem : (∀ i, rowLo b02_p01 i ≤ g i ∧ g i ≤ rowHi b02_p01 i) ∨ (∀ i, rowLo b02_p02 i ≤ g i ∧ g i ≤ rowHi b02_p02 i) ∨ (∀ i, rowLo b02_p03 i ≤ g i ∧ g i ≤ rowHi b02_p03 i) ∨ (∀ i, rowLo b02_p04 i ≤ g i ∧ g i ≤ rowHi b02_p04 i) ∨ (∀ i, rowLo b02_p05 i ≤ g i ∧ g i ≤ rowHi b02_p05 i) ∨ (∀ i, rowLo b02_p06 i ≤ g i ∧ g i ≤ rowHi b02_p06 i) ∨ (∀ i, rowLo b02_p07 i ≤ g i ∧ g i ≤ rowHi b02_p07 i) ∨ (∀ i, rowLo b02_p08 i ≤ g i ∧ g i ≤ rowHi b02_p08 i) ∨ (∀ i, rowLo b02_p09 i ≤ g i ∧ g i ≤ rowHi b02_p09 i) ∨ (∀ i, rowLo b02_p10 i ≤ g i ∧ g i ≤ rowHi b02_p10 i) ∨ (∀ i, rowLo b02_p11 i ≤ g i ∧ g i ≤ rowHi b02_p11 i) ∨ (∀ i, rowLo b02_p12 i ≤ g i ∧ g i ≤ rowHi b02_p12 i) ∨ (∀ i, rowLo b02_p13 i ≤ g i ∧ g i ≤ rowHi b02_p13 i) ∨ (∀ i, rowLo b02_p14 i ≤ g i ∧ g i ≤ rowHi b02_p14 i) ∨ (∀ i, rowLo b02_p15 i ≤ g i ∧ g i ≤ rowHi b02_p15 i) ∨ (∀ i, rowLo b02_p16 i ≤ g i ∧ g i ≤ rowHi b02_p16 i) ∨ (∀ i, rowLo b02_p17 i ≤ g i ∧ g i ≤ rowHi b02_p17 i) ∨ (∀ i, rowLo b02_p18 i ≤ g i ∧ g i ≤ rowHi b02_p18 i) ∨ (∀ i, rowLo b02_p19 i ≤ g i ∧ g i ≤ rowHi b02_p19 i) ∨ (∀ i, rowLo b02_p20 i ≤ g i ∧ g i ≤ rowHi b02_p20 i) ∨ (∀ i, rowLo b02_p21 i ≤ g i ∧ g i ≤ rowHi b02_p21 i) ∨ (∀ i, rowLo b02_p22 i ≤ g i ∧ g i ≤ rowHi b02_p22 i) ∨ (∀ i, rowLo b02_p23 i ≤ g i ∧ g i ≤ rowHi b02_p23 i) ∨ (∀ i, rowLo b02_p24 i ≤ g i ∧ g i ≤ rowHi b02_p24 i) ∨ (∀ i, rowLo b02_p25 i ≤ g i ∧ g i ≤ rowHi b02_p25 i) ∨ (∀ i, rowLo b02_p26 i ≤ g i ∧ g i ≤ rowHi b02_p26 i) ∨ (∀ i, rowLo b02_p27 i ≤ g i ∧ g i ≤ rowHi b02_p27 i) ∨ (∀ i, rowLo b02_p28 i ≤ g i ∧ g i ≤ rowHi b02_p28 i) ∨ (∀ i, rowLo b02_p29 i ≤ g i ∧ g i ≤ rowHi b02_p29 i) ∨ (∀ i, rowLo b02_p30 i ≤ g i ∧ g i ≤ rowHi b02_p30 i) ∨ (∀ i, rowLo b02_p31 i ≤ g i ∧ g i ≤ rowHi b02_p31 i) ∨ (∀ i, rowLo b02_p32 i ≤ g i ∧ g i ≤ rowHi b02_p32 i) ∨ (∀ i, rowLo b02_p33 i ≤ g i ∧ g i ≤ rowHi b02_p33 i) ∨ (∀ i, rowLo b02_p34 i ≤ g i ∧ g i ≤ rowHi b02_p34 i) ∨ (∀ i, rowLo b02_p35 i ≤ g i ∧ g i ≤ rowHi b02_p35 i) ∨ (∀ i, rowLo b02_p36 i ≤ g i ∧ g i ≤ rowHi b02_p36 i) ∨ (∀ i, rowLo b02_p37 i ≤ g i ∧ g i ≤ rowHi b02_p37 i) ∨ (∀ i, rowLo b02_p38 i ≤ g i ∧ g i ≤ rowHi b02_p38 i) ∨ (∀ i, rowLo b02_p39 i ≤ g i ∧ g i ≤ rowHi b02_p39 i) ∨ (∀ i, rowLo b02_p40 i ≤ g i ∧ g i ≤ rowHi b02_p40 i) ∨ (∀ i, rowLo b02_p41 i ≤ g i ∧ g i ≤ rowHi b02_p41 i) ∨ (∀ i, rowLo b02_p42 i ≤ g i ∧ g i ≤ rowHi b02_p42 i) ∨ (∀ i, rowLo b02_p43 i ≤ g i ∧ g i ≤ rowHi b02_p43 i) ∨ (∀ i, rowLo b02_p44 i ≤ g i ∧ g i ≤ rowHi b02_p44 i) ∨ (∀ i, rowLo b02_p45 i ≤ g i ∧ g i ≤ rowHi b02_p45 i) ∨ (∀ i, rowLo b02_p46 i ≤ g i ∧ g i ≤ rowHi b02_p46 i) ∨ (∀ i, rowLo b02_p47 i ≤ g i ∧ g i ≤ rowHi b02_p47 i) ∨ (∀ i, rowLo b02_p48 i ≤ g i ∧ g i ≤ rowHi b02_p48 i) ∨ (∀ i, rowLo b02_p49 i ≤ g i ∧ g i ≤ rowHi b02_p49 i) ∨ (∀ i, rowLo b02_p50 i ≤ g i ∧ g i ≤ rowHi b02_p50 i) ∨ (∀ i, rowLo b02_p51 i ≤ g i ∧ g i ≤ rowHi b02_p51 i) ∨ (∀ i, rowLo b02_p52 i ≤ g i ∧ g i ≤ rowHi b02_p52 i) ∨ (∀ i, rowLo b02_p53 i ≤ g i ∧ g i ≤ rowHi b02_p53 i) ∨ (∀ i, rowLo b02_p54 i ≤ g i ∧ g i ≤ rowHi b02_p54 i) ∨ (∀ i, rowLo b02_p55 i ≤ g i ∧ g i ≤ rowHi b02_p55 i) ∨ (∀ i, rowLo b02_p56 i ≤ g i ∧ g i ≤ rowHi b02_p56 i) ∨ (∀ i, rowLo b02_p57 i ≤ g i ∧ g i ≤ rowHi b02_p57 i) ∨ (∀ i, rowLo b02_p58 i ≤ g i ∧ g i ≤ rowHi b02_p58 i) ∨ (∀ i, rowLo b02_p59 i ≤ g i ∧ g i ≤ rowHi b02_p59 i) ∨ (∀ i, rowLo b02_p60 i ≤ g i ∧ g i ≤ rowHi b02_p60 i) ∨ (∀ i, rowLo b02_p61 i ≤ g i ∧ g i ≤ rowHi b02_p61 i) ∨ (∀ i, rowLo b02_p62 i ≤ g i ∧ g i ≤ rowHi b02_p62 i) ∨ (∀ i, rowLo b02_p63 i ≤ g i ∧ g i ≤ rowHi b02_p63 i) ∨ (∀ i, rowLo b02_p64 i ≤ g i ∧ g i ≤ rowHi b02_p64 i)) :
    Fresh.BandNoCarve.BandCertData5T g := by
  rcases hmem with h01 | h02 | h03 | h04 | h05 | h06 | h07 | h08 | h09 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48 | h49 | h50 | h51 | h52 | h53 | h54 | h55 | h56 | h57 | h58 | h59 | h60 | h61 | h62 | h63 | h64
  · exact x24row_cert b02_p01 ((rowOKB_iff b02_p01).mp rowOK_b02_p01) h01
  · exact x24row_cert b02_p02 ((rowOKB_iff b02_p02).mp rowOK_b02_p02) h02
  · exact x24row_cert b02_p03 ((rowOKB_iff b02_p03).mp rowOK_b02_p03) h03
  · exact x24row_cert b02_p04 ((rowOKB_iff b02_p04).mp rowOK_b02_p04) h04
  · exact x24row_cert b02_p05 ((rowOKB_iff b02_p05).mp rowOK_b02_p05) h05
  · exact x24row_cert b02_p06 ((rowOKB_iff b02_p06).mp rowOK_b02_p06) h06
  · exact x24row_cert b02_p07 ((rowOKB_iff b02_p07).mp rowOK_b02_p07) h07
  · exact x24row_cert b02_p08 ((rowOKB_iff b02_p08).mp rowOK_b02_p08) h08
  · exact x24row_cert b02_p09 ((rowOKB_iff b02_p09).mp rowOK_b02_p09) h09
  · exact x24row_cert b02_p10 ((rowOKB_iff b02_p10).mp rowOK_b02_p10) h10
  · exact x24row_cert b02_p11 ((rowOKB_iff b02_p11).mp rowOK_b02_p11) h11
  · exact x24row_cert b02_p12 ((rowOKB_iff b02_p12).mp rowOK_b02_p12) h12
  · exact x24row_cert b02_p13 ((rowOKB_iff b02_p13).mp rowOK_b02_p13) h13
  · exact x24row_cert b02_p14 ((rowOKB_iff b02_p14).mp rowOK_b02_p14) h14
  · exact x24row_cert b02_p15 ((rowOKB_iff b02_p15).mp rowOK_b02_p15) h15
  · exact x24row_cert b02_p16 ((rowOKB_iff b02_p16).mp rowOK_b02_p16) h16
  · exact x24row_cert b02_p17 ((rowOKB_iff b02_p17).mp rowOK_b02_p17) h17
  · exact x24row_cert b02_p18 ((rowOKB_iff b02_p18).mp rowOK_b02_p18) h18
  · exact x24row_cert b02_p19 ((rowOKB_iff b02_p19).mp rowOK_b02_p19) h19
  · exact x24row_cert b02_p20 ((rowOKB_iff b02_p20).mp rowOK_b02_p20) h20
  · exact x24row_cert b02_p21 ((rowOKB_iff b02_p21).mp rowOK_b02_p21) h21
  · exact x24row_cert b02_p22 ((rowOKB_iff b02_p22).mp rowOK_b02_p22) h22
  · exact x24row_cert b02_p23 ((rowOKB_iff b02_p23).mp rowOK_b02_p23) h23
  · exact x24row_cert b02_p24 ((rowOKB_iff b02_p24).mp rowOK_b02_p24) h24
  · exact x24row_cert b02_p25 ((rowOKB_iff b02_p25).mp rowOK_b02_p25) h25
  · exact x24row_cert b02_p26 ((rowOKB_iff b02_p26).mp rowOK_b02_p26) h26
  · exact x24row_cert b02_p27 ((rowOKB_iff b02_p27).mp rowOK_b02_p27) h27
  · exact x24row_cert b02_p28 ((rowOKB_iff b02_p28).mp rowOK_b02_p28) h28
  · exact x24row_cert b02_p29 ((rowOKB_iff b02_p29).mp rowOK_b02_p29) h29
  · exact x24row_cert b02_p30 ((rowOKB_iff b02_p30).mp rowOK_b02_p30) h30
  · exact x24row_cert b02_p31 ((rowOKB_iff b02_p31).mp rowOK_b02_p31) h31
  · exact x24row_cert b02_p32 ((rowOKB_iff b02_p32).mp rowOK_b02_p32) h32
  · exact x24row_cert b02_p33 ((rowOKB_iff b02_p33).mp rowOK_b02_p33) h33
  · exact x24row_cert b02_p34 ((rowOKB_iff b02_p34).mp rowOK_b02_p34) h34
  · exact x24row_cert b02_p35 ((rowOKB_iff b02_p35).mp rowOK_b02_p35) h35
  · exact x24row_cert b02_p36 ((rowOKB_iff b02_p36).mp rowOK_b02_p36) h36
  · exact x24row_cert b02_p37 ((rowOKB_iff b02_p37).mp rowOK_b02_p37) h37
  · exact x24row_cert b02_p38 ((rowOKB_iff b02_p38).mp rowOK_b02_p38) h38
  · exact x24row_cert b02_p39 ((rowOKB_iff b02_p39).mp rowOK_b02_p39) h39
  · exact x24row_cert b02_p40 ((rowOKB_iff b02_p40).mp rowOK_b02_p40) h40
  · exact x24row_cert b02_p41 ((rowOKB_iff b02_p41).mp rowOK_b02_p41) h41
  · exact x24row_cert b02_p42 ((rowOKB_iff b02_p42).mp rowOK_b02_p42) h42
  · exact x24row_cert b02_p43 ((rowOKB_iff b02_p43).mp rowOK_b02_p43) h43
  · exact x24row_cert b02_p44 ((rowOKB_iff b02_p44).mp rowOK_b02_p44) h44
  · exact x24row_cert b02_p45 ((rowOKB_iff b02_p45).mp rowOK_b02_p45) h45
  · exact x24row_cert b02_p46 ((rowOKB_iff b02_p46).mp rowOK_b02_p46) h46
  · exact x24row_cert b02_p47 ((rowOKB_iff b02_p47).mp rowOK_b02_p47) h47
  · exact x24row_cert b02_p48 ((rowOKB_iff b02_p48).mp rowOK_b02_p48) h48
  · exact x24row_cert b02_p49 ((rowOKB_iff b02_p49).mp rowOK_b02_p49) h49
  · exact x24row_cert b02_p50 ((rowOKB_iff b02_p50).mp rowOK_b02_p50) h50
  · exact x24row_cert b02_p51 ((rowOKB_iff b02_p51).mp rowOK_b02_p51) h51
  · exact x24row_cert b02_p52 ((rowOKB_iff b02_p52).mp rowOK_b02_p52) h52
  · exact x24row_cert b02_p53 ((rowOKB_iff b02_p53).mp rowOK_b02_p53) h53
  · exact x24row_cert b02_p54 ((rowOKB_iff b02_p54).mp rowOK_b02_p54) h54
  · exact x24row_cert b02_p55 ((rowOKB_iff b02_p55).mp rowOK_b02_p55) h55
  · exact x24row_cert b02_p56 ((rowOKB_iff b02_p56).mp rowOK_b02_p56) h56
  · exact x24row_cert b02_p57 ((rowOKB_iff b02_p57).mp rowOK_b02_p57) h57
  · exact x24row_cert b02_p58 ((rowOKB_iff b02_p58).mp rowOK_b02_p58) h58
  · exact x24row_cert b02_p59 ((rowOKB_iff b02_p59).mp rowOK_b02_p59) h59
  · exact x24row_cert b02_p60 ((rowOKB_iff b02_p60).mp rowOK_b02_p60) h60
  · exact x24row_cert b02_p61 ((rowOKB_iff b02_p61).mp rowOK_b02_p61) h61
  · exact x24row_cert b02_p62 ((rowOKB_iff b02_p62).mp rowOK_b02_p62) h62
  · exact x24row_cert b02_p63 ((rowOKB_iff b02_p63).mp rowOK_b02_p63) h63
  · exact x24row_cert b02_p64 ((rowOKB_iff b02_p64).mp rowOK_b02_p64) h64

#print axioms splitCover_b02

end Fresh.X24SplitPilot
