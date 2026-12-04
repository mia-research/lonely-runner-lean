import ClaudeRoot1RollingDec3V2SelectV2

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

Actual state: Y -> V2 (x1 clear at Y: 17g1 ≤ 7g5; x2 active at Y: 7g5 < 17g2),
then the selected V2 -> X4 = 17/g4 (`X4Sel`, pending SelectV2). Reading 17gi/g4.
History used: B4 (15g2 < 9g4 < 17g2), X4Sel's comparisons, h2, YEntry.

At X4:
  x0, x2, x4 clear (laps 0, 1, 2); x2 since 9g4 < 17g2 (its old exit 9);
  x3 clear (lap 1) from the actual entry: 17g3 ≤ 15g4 (`rx_x3_face`);
  x1 blocked iff X1W: 7g4 < 17g1 < 9g4 (lap 1, opening 9/g1);
     under X4Sel this is a FRESH return: 9g1 ≤ 7g2 (`rx_x1_fresh`);
  x5 blocked iff X5W: 23g4 < 17g5 < 25g4 (lap 3, opening 25/g5);
  x6 blocked iff X6Wa: 79g4 < 17g6 < 81g4 (lap 10, opening 81/g6) or
     X6Wb: 87g4 < 17g6 < 89g4 (lap 11, opening 89/g6);
     under X4Sel, X6Wa forces ¬B6 (`rx_x6a_notB6`).
Selector fact: an active fresh x1 is the latest opening at X4 (9/g1 beats
25/g5, 81/g6, 89/g6 since g1 ≤ 7/3), so X4 -> 9/g1 (`rx_X4_move_to_x1`).
-/

namespace N8Review.ClaudeRoot1X4Phase

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1RollingV2Select

def X1W (g : Fin 7 → ℝ) : Prop := 7*g 4 < 17*g 1 ∧ 17*g 1 < 9*g 4
def X5W (g : Fin 7 → ℝ) : Prop := 23*g 4 < 17*g 5 ∧ 17*g 5 < 25*g 4
def X6Wa (g : Fin 7 → ℝ) : Prop := 79*g 4 < 17*g 6 ∧ 17*g 6 < 81*g 4
def X6Wb (g : Fin 7 → ℝ) : Prop := 87*g 4 < 17*g 6 ∧ 17*g 6 < 89*g 4
def X4Clear (g : Fin 7 → ℝ) : Prop := ¬ X1W g ∧ ¬ X5W g ∧ ¬ X6Wa g ∧ ¬ X6Wb g

/-- x3 at X4 from the actual Y entry (direct, Z excluded, W). -/
theorem rx_x3_face {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h2 : 7*g 5 < 17*g 2) (hb4 : B4 g) : 17*g 3 ≤ 15*g 4 := by
  have hl : 15*g 2 < 9*g 4 := hb4.1
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases hE with ⟨h5, _⟩ | ⟨_, _, hz⟩ | ⟨hW, _, _⟩
  · have := h5.1
    linarith
  · exfalso
    linarith
  · have := hW.1
    linarith

theorem rx_X4_clear_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb4 : B4 g)
    (h3x : 17*g 3 ≤ 15*g 4) (i : Fin 7)
    (hi1 : i ≠ 1) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(17/g 4/8)) := by
  have hu : 9*g 4 < 17*g 2 := hb4.2
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(17/g 4/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi1 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 2*(17/g 4/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(17/g 4/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(17/g 4/8))
    apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · exact (hi5 rfl).elim
  · exact (hi6 rfl).elim

theorem rx_x1_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) (n1 : ¬ X1W g) :
    (1/8:ℝ) ≤ distInt (g 1*(17/g 4/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  by_cases hle : 17*g 1 ≤ 7*g 4
  · apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · have hhi : 9*g 4 ≤ 17*g 1 := by
      by_contra hh
      exact n1 ⟨lt_of_not_ge hle, lt_of_not_ge hh⟩
    apply ratio_clear hpos 1 <;> norm_num <;> linarith

theorem rx_x5_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) (n5 : ¬ X5W g) :
    (1/8:ℝ) ≤ distInt (g 5*(17/g 4/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  by_cases hle : 17*g 5 ≤ 23*g 4
  · apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · have hhi : 25*g 4 ≤ 17*g 5 := by
      by_contra hh
      exact n5 ⟨lt_of_not_ge hle, lt_of_not_ge hh⟩
    apply ratio_clear hpos 3 <;> norm_num <;> linarith

theorem rx_x6_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb4 : B4 g)
    (na : ¬ X6Wa g) (nb : ¬ X6Wb g) :
    (1/8:ℝ) ≤ distInt (g 6*(17/g 4/8)) := by
  have hu : 9*g 4 < 17*g 2 := hb4.2
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  by_cases a : 17*g 6 ≤ 79*g 4
  · apply ratio_clear hpos 9 <;> norm_num <;> linarith
  have a' : 81*g 4 ≤ 17*g 6 := by
    by_contra hh
    exact na ⟨lt_of_not_ge a, lt_of_not_ge hh⟩
  by_cases b : 17*g 6 ≤ 87*g 4
  · apply ratio_clear hpos 10 <;> norm_num <;> linarith
  have b' : 89*g 4 ≤ 17*g 6 := by
    by_contra hh
    exact nb ⟨lt_of_not_ge b, lt_of_not_ge hh⟩
  apply ratio_clear hpos 11 <;> norm_num <;> linarith

theorem rx_X4_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb4 : B4 g)
    (h3x : 17*g 3 ≤ 15*g 4) (hC : X4Clear g) :
    step (readings g) (17/g 4/8) = 17/g 4/8 := by
  obtain ⟨n1, n5, na, nb⟩ := hC
  apply parent_step_eq_of_clear (R := 17/g 4)
  intro i
  apply not_lt_of_ge
  by_cases hi1 : i = 1
  · subst i; exact rx_x1_clear hp n1
  · by_cases hi5 : i = 5
    · subst i; exact rx_x5_clear hp n5
    · by_cases hi6 : i = 6
      · subst i; exact rx_x6_clear hp hb4 na nb
      · exact rx_X4_clear_core hp hb4 h3x i hi1 hi5 hi6

/-- Landing of the selected V2 -> X4 step, on the exact subfamily X4Clear. -/
theorem rx_X4_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h2 : 7*g 5 < 17*g 2) (hs : X4Sel g) (hC : X4Clear g) :
    CascadeFixes (readings g) (17/g 4/8) :=
  fixes_after_zero_moves (rx_X4_step_fixed hp hs.1 (rx_x3_face hp hE h2 hs.1) hC)

/-- Under X4Sel an active x1 at X4 is a fresh return: x1 was low at V2. -/
theorem rx_x1_fresh {g : Fin 7 → ℝ} (hp : Root1Domain g) (hs : X4Sel g)
    (hw : X1W g) : 9*g 1 ≤ 7*g 2 := by
  obtain ⟨hb4, s1, _⟩ := hs
  have hu : 9*g 4 < 17*g 2 := hb4.2
  have hw2 : 17*g 1 < 9*g 4 := hw.2
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_contra h
  by_cases hb1 : B1 g
  · have := s1 hb1
    linarith
  · have he : g 2 ≤ g 1 := by
      by_contra h'
      exact hb1 ⟨lt_of_not_ge h, lt_of_not_ge h'⟩
    linarith

/-- Under X4Sel, x6 in its lap-10 window at X4 was not active at V2. -/
theorem rx_x6a_notB6 {g : Fin 7 → ℝ} (hs : X4Sel g) (hw : X6Wa g) : ¬ B6 g := by
  intro hb6
  have h1 := hs.2.2 hb6
  have h2 := hw.2
  linarith

#print axioms rx_x3_face
#print axioms rx_X4_clear_core
#print axioms rx_x1_clear
#print axioms rx_x5_clear
#print axioms rx_x6_clear
#print axioms rx_X4_step_fixed
#print axioms rx_X4_fixes
#print axioms rx_x1_fresh
#print axioms rx_x6a_notB6

end N8Review.ClaudeRoot1X4Phase
