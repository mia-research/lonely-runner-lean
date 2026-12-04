import ClaudeRoot1X4RollingDec3MoveV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

Landing at the FRESH V1f = 9/g1, reached Y -> V2 -> X4 -> V1f
(`rx_X4_move_to_x1`, [L]). Not the RollingV1 recapture landing: the bound
g1 > 343/153 is NOT used. History used (all actual):
  B4 : 15g2 < 9g4 < 17g2   (X4 selected at V2)
  X1W: 7g4 < 17g1 < 9g4    (x1 active at X4)
  hf : 9g1 ≤ 7g2           (fresh: [L] rx_x1_fresh under X4Sel)
  h2 : 7g5 < 17g2          (x2 active at Y)
Derived: 35/17 < g1 ≤ 7/3;  g2 < (51/35)g1.
Readings 9gi/g1:
  x0, x1 clear; x2 in [81/7, 459/35) clear (lap 1); x4 in (17, 153/7) clear (lap 2);
  x3 > 15 always; blocked iff 9g3 < 17g1 (lap 2, opening 17/g3);
  x5 in [27, 23409/735): blocked iff 31g1 < 9g5 (lap 4, opening 33/g5);
  x6 > 95 always, < 119: blocked iff 9g6 < 97g1 (lap 12, 97/g6),
     103g1 < 9g6 < 105g1 (lap 13, 105/g6), 111g1 < 9g6 < 113g1 (lap 14, 113/g6).
-/

namespace N8Review.ClaudeRoot1X4FreshPhase

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1X4Phase

def F6b (g : Fin 7 → ℝ) : Prop := 103*g 1 < 9*g 6 ∧ 9*g 6 < 105*g 1
def F6c (g : Fin 7 → ℝ) : Prop := 111*g 1 < 9*g 6 ∧ 9*g 6 < 113*g 1

/-- Clearance at the fresh V1f: x3, x5, x6 out of their derived windows. -/
def V1fClear (g : Fin 7 → ℝ) : Prop :=
  17*g 1 ≤ 9*g 3 ∧ 9*g 5 ≤ 31*g 1 ∧ 97*g 1 ≤ 9*g 6 ∧ ¬ F6b g ∧ ¬ F6c g

theorem rf_g1_bounds {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : X1W g)
    (hf : 9*g 1 ≤ 7*g 2) : 35 < 17*g 1 ∧ 3*g 1 ≤ 7 := by
  have hw1 : 7*g 4 < 17*g 1 := hw.1
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  constructor <;> linarith

theorem rf_clear_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb4 : B4 g)
    (hw : X1W g) (i : Fin 7) (hi3 : i ≠ 3) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 1/8)) := by
  have hl : 15*g 2 < 9*g 4 := hb4.1
  have hw1 : 7*g 4 < 17*g 1 := hw.1
  have hw2 : 17*g 1 < 9*g 4 := hw.2
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 1 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 1/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 1/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 1/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · exact (hi3 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 1/8))
    apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · exact (hi5 rfl).elim
  · exact (hi6 rfl).elim

theorem rf_x3_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) (h : 17*g 1 ≤ 9*g 3) :
    (1/8:ℝ) ≤ distInt (g 3*(9/g 1/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 1) 2 <;> norm_num <;> linarith

theorem rf_x3_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hf : 9*g 1 ≤ 7*g 2)
    (h : 9*g 3 < 17*g 1) :
    InWay (g 3) (9/g 1/8) ∧ nextOpening (g 3) (9/g 1/8) = 17/g 3/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 3) (C := 9) (q := g 1)
    (by linarith : (0:ℝ)<g 1) 2 (by norm_num <;> linarith) (by norm_num <;> linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 3) (9/g 1/8) = (((2:ℤ):ℝ)+1/8)/g 3 := hh.2
       _ = 17/g 3/8 := by ring

theorem rf_x5_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) (hf : 9*g 1 ≤ 7*g 2)
    (h : 9*g 5 ≤ 31*g 1) : (1/8:ℝ) ≤ distInt (g 5*(9/g 1/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 1) 3 <;> norm_num <;> linarith

theorem rf_x5_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb4 : B4 g)
    (hw : X1W g) (h2 : 7*g 5 < 17*g 2) (h : 31*g 1 < 9*g 5) :
    InWay (g 5) (9/g 1/8) ∧ nextOpening (g 5) (9/g 1/8) = 33/g 5/8 := by
  have hl : 15*g 2 < 9*g 4 := hb4.1
  have hw1 : 7*g 4 < 17*g 1 := hw.1
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 5) (C := 9) (q := g 1)
    (by linarith : (0:ℝ)<g 1) 4 (by norm_num <;> linarith) (by norm_num <;> linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 5) (9/g 1/8) = (((4:ℤ):ℝ)+1/8)/g 5 := hh.2
       _ = 33/g 5/8 := by ring

theorem rf_x6_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : X1W g)
    (ha : 97*g 1 ≤ 9*g 6) (nb : ¬ F6b g) (nc : ¬ F6c g) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 1/8)) := by
  have hw1 : 7*g 4 < 17*g 1 := hw.1
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 1 := by linarith
  by_cases b : 9*g 6 ≤ 103*g 1
  · apply ratio_clear hpos 12 <;> norm_num <;> linarith
  have b' : 105*g 1 ≤ 9*g 6 := by
    by_contra hh
    exact nb ⟨lt_of_not_ge b, lt_of_not_ge hh⟩
  by_cases c : 9*g 6 ≤ 111*g 1
  · apply ratio_clear hpos 13 <;> norm_num <;> linarith
  have c' : 113*g 1 ≤ 9*g 6 := by
    by_contra hh
    exact nc ⟨lt_of_not_ge c, lt_of_not_ge hh⟩
  apply ratio_clear hpos 14 <;> norm_num <;> linarith

theorem rf_x6a_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hf : 9*g 1 ≤ 7*g 2)
    (h : 9*g 6 < 97*g 1) :
    InWay (g 6) (9/g 1/8) ∧ nextOpening (g 6) (9/g 1/8) = 97/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 6) (C := 9) (q := g 1)
    (by linarith : (0:ℝ)<g 1) 12 (by norm_num <;> linarith) (by norm_num <;> linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 6) (9/g 1/8) = (((12:ℤ):ℝ)+1/8)/g 6 := hh.2
       _ = 97/g 6/8 := by ring

/-- The fresh V1f is fixed exactly off the derived windows. -/
theorem rf_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb4 : B4 g)
    (hw : X1W g) (hf : 9*g 1 ≤ 7*g 2) (hC : V1fClear g) :
    step (readings g) (9/g 1/8) = 9/g 1/8 := by
  obtain ⟨c3, c5, c6a, nb, nc⟩ := hC
  apply parent_step_eq_of_clear (R := 9/g 1)
  intro i
  apply not_lt_of_ge
  by_cases hi3 : i = 3
  · subst i; exact rf_x3_clear hp c3
  · by_cases hi5 : i = 5
    · subst i; exact rf_x5_clear hp hf c5
    · by_cases hi6 : i = 6
      · subst i; exact rf_x6_clear hp hw c6a nb nc
      · exact rf_clear_core hp hb4 hw i hi3 hi5 hi6

/-- Selector facts at V1f, valid on all Root1: x5's lap-4 opening beats x6's
lap-12 opening (97g5 < 33g6), and x3's lap-2 opening beats x6's lap-14
opening (17g6 < 113g3). -/
theorem rf_x5_over_x6a {g : Fin 7 → ℝ} (hp : Root1Domain g) : 97*g 5 < 33*g 6 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  linarith

theorem rf_x3_over_x6c {g : Fin 7 → ℝ} (hp : Root1Domain g) : 17*g 6 < 113*g 3 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  linarith

#print axioms rf_g1_bounds
#print axioms rf_clear_core
#print axioms rf_x3_clear
#print axioms rf_x3_phase
#print axioms rf_x5_clear
#print axioms rf_x5_phase
#print axioms rf_x6_clear
#print axioms rf_x6a_phase
#print axioms rf_step_fixed
#print axioms rf_x5_over_x6a
#print axioms rf_x3_over_x6c

end N8Review.ClaudeRoot1X4FreshPhase
