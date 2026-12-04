import ClaudeRoot1RollingDec3V2PhaseV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, task RW2-ROOT1-RETURNS). NOT compiled
here; root owns the compiler.

V1 = 9/g1 reached from V2 = 9/g2 when x1 RETURNS AT V2 (`B1 g`:
7g2 < 9g1 ∧ g1 < g2) after being clear at Y (`h1c : 17g1 ≤ 7g5`).
The accepted `rn_V1_step_fixed` (which assumes 7g5 < 17g1) is NOT used, and the
accepted x3 face (which needs a slow return at Y with d = g1) is NOT used.
Only the actual history is used: h1c, h2 : 7g5 < 17g2, B1.

Derived bound: 153g1 > 343 (9g1 > 7g2 > 343/17).
Readers at V1 (reading 9gi/g1):
  x0, x1, x2 clear (laps 0, 1, 1; x2 since 63g2 < 81g1);
  x3: clear unless 15g1 < 9g3 < 17g1 (lap 2);
  x4: clear unless lap 2 (15g1,17g1) or lap 3 (23g1,25g1); 9g4 < 25g1 always;
  x5: 9g5 ≥ (153/7)g1, 9g5 < (1377/49)g1; clear unless lap 3 (23g1,25g1);
  x6: 75 < reading < 105; clear unless in (79,81),(87,89),(95,97),(103,105).
History reductions:
  x4 in lap 2 at V1, under the V1 selector, forces g4 = 5 ∧ g2 = 3 (the closed
    V2 face 9g4 = 15g2);
  x4 in lap 3 at V1 forces 17g2 < 9g4 and 23g1 < 54;
  x6 in (79g1,81g1) at V1, under the V1 selector, forces 9g6 ≤ 79g2.
-/

namespace N8Review.ClaudeRoot1RollingV1Landing

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1RollingV2Phase

def W3 (g : Fin 7 → ℝ) : Prop := 15*g 1 < 9*g 3 ∧ 9*g 3 < 17*g 1
def W4a (g : Fin 7 → ℝ) : Prop := 15*g 1 < 9*g 4 ∧ 9*g 4 < 17*g 1
def W4b (g : Fin 7 → ℝ) : Prop := 23*g 1 < 9*g 4 ∧ 9*g 4 < 25*g 1
def W5 (g : Fin 7 → ℝ) : Prop := 23*g 1 < 9*g 5 ∧ 9*g 5 < 25*g 1
def W6a (g : Fin 7 → ℝ) : Prop := 79*g 1 < 9*g 6 ∧ 9*g 6 < 81*g 1
def W6b (g : Fin 7 → ℝ) : Prop := 87*g 1 < 9*g 6 ∧ 9*g 6 < 89*g 1
def W6c (g : Fin 7 → ℝ) : Prop := 95*g 1 < 9*g 6 ∧ 9*g 6 < 97*g 1
def W6d (g : Fin 7 → ℝ) : Prop := 103*g 1 < 9*g 6 ∧ 9*g 6 < 105*g 1

/-- Clearance at the new V1 (reached through V2): every possible blocker absent. -/
def V1Clear (g : Fin 7 → ℝ) : Prop :=
  ¬ W3 g ∧ ¬ W4a g ∧ ¬ W4b g ∧ ¬ W5 g ∧ ¬ W6a g ∧ ¬ W6b g ∧ ¬ W6c g ∧ ¬ W6d g

theorem rv_V1_clear_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb1 : B1 g)
    (i : Fin 7) (hi3 : i ≠ 3) (hi4 : i ≠ 4) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 1/8)) := by
  obtain ⟨ha, hb⟩ := hb1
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
  · exact (hi4 rfl).elim
  · exact (hi5 rfl).elim
  · exact (hi6 rfl).elim

theorem rv_V1_x3_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) (n3 : ¬ W3 g) :
    (1/8:ℝ) ≤ distInt (g 3*(9/g 1/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 1 := by linarith
  by_cases hle : 9*g 3 ≤ 15*g 1
  · apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · have hhi : 17*g 1 ≤ 9*g 3 := by
      by_contra hh
      exact n3 ⟨lt_of_not_ge hle, lt_of_not_ge hh⟩
    apply ratio_clear hpos 2 <;> norm_num <;> linarith

theorem rv_V1_x4_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (hb1 : B1 g) (n4a : ¬ W4a g) (n4b : ¬ W4b g) :
    (1/8:ℝ) ≤ distInt (g 4*(9/g 1/8)) := by
  have ha : 7*g 2 < 9*g 1 := hb1.1
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 1 := by linarith
  by_cases hle : 9*g 4 ≤ 15*g 1
  · apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · have hhi : 17*g 1 ≤ 9*g 4 := by
      by_contra hh
      exact n4a ⟨lt_of_not_ge hle, lt_of_not_ge hh⟩
    by_cases hle2 : 9*g 4 ≤ 23*g 1
    · apply ratio_clear hpos 2 <;> norm_num <;> linarith
    · have hhi2 : 25*g 1 ≤ 9*g 4 := by
        by_contra hh
        exact n4b ⟨lt_of_not_ge hle2, lt_of_not_ge hh⟩
      exfalso
      linarith

theorem rv_V1_x5_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (h1c : 17*g 1 ≤ 7*g 5) (hb1 : B1 g) (n5 : ¬ W5 g) :
    (1/8:ℝ) ≤ distInt (g 5*(9/g 1/8)) := by
  have ha : 7*g 2 < 9*g 1 := hb1.1
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 1 := by linarith
  by_cases hle : 9*g 5 ≤ 23*g 1
  · apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · have hhi : 25*g 1 ≤ 9*g 5 := by
      by_contra hh
      exact n5 ⟨lt_of_not_ge hle, lt_of_not_ge hh⟩
    apply ratio_clear hpos 3 <;> norm_num <;> linarith

theorem rv_V1_x6_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (hb1 : B1 g)
    (na : ¬ W6a g) (nb : ¬ W6b g) (nc : ¬ W6c g) (nd : ¬ W6d g) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 1/8)) := by
  have ha : 7*g 2 < 9*g 1 := hb1.1
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 1 := by linarith
  by_cases a : 9*g 6 ≤ 79*g 1
  · apply ratio_clear hpos 9 <;> norm_num <;> linarith
  have a' : 81*g 1 ≤ 9*g 6 := by
    by_contra hh
    exact na ⟨lt_of_not_ge a, lt_of_not_ge hh⟩
  by_cases b : 9*g 6 ≤ 87*g 1
  · apply ratio_clear hpos 10 <;> norm_num <;> linarith
  have b' : 89*g 1 ≤ 9*g 6 := by
    by_contra hh
    exact nb ⟨lt_of_not_ge b, lt_of_not_ge hh⟩
  by_cases c : 9*g 6 ≤ 95*g 1
  · apply ratio_clear hpos 11 <;> norm_num <;> linarith
  have c' : 97*g 1 ≤ 9*g 6 := by
    by_contra hh
    exact nc ⟨lt_of_not_ge c, lt_of_not_ge hh⟩
  by_cases d : 9*g 6 ≤ 103*g 1
  · apply ratio_clear hpos 12 <;> norm_num <;> linarith
  have d' : 105*g 1 ≤ 9*g 6 := by
    by_contra hh
    exact nd ⟨lt_of_not_ge d, lt_of_not_ge hh⟩
  exfalso
  linarith

/-- The new V1 is fixed exactly when every derived blocker is absent. -/
theorem rv_V1_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (h1c : 17*g 1 ≤ 7*g 5) (hb1 : B1 g) (hV : V1Clear g) :
    step (readings g) (9/g 1/8) = 9/g 1/8 := by
  obtain ⟨n3, n4a, n4b, n5, na, nb, nc, nd⟩ := hV
  apply parent_step_eq_of_clear (R := 9/g 1)
  intro i
  apply not_lt_of_ge
  by_cases hi3 : i = 3
  · subst i; exact rv_V1_x3_clear hp n3
  · by_cases hi4 : i = 4
    · subst i; exact rv_V1_x4_clear hp h2 hb1 n4a n4b
    · by_cases hi5 : i = 5
      · subst i; exact rv_V1_x5_clear hp h2 h1c hb1 n5
      · by_cases hi6 : i = 6
        · subst i; exact rv_V1_x6_clear hp h2 hb1 na nb nc nd
        · exact rv_V1_clear_core hp hb1 i hi3 hi4 hi5 hi6

/-- x4 in lap 2 at V1 under the V1 selector: only the closed V2 face. -/
theorem rv_V1_x4a_tie {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb1 : B1 g)
    (s4 : B4 g → 17*g 1 ≤ 9*g 4) (hw : W4a g) : g 4 = 5 ∧ g 2 = 3 := by
  have hlt : g 1 < g 2 := hb1.2
  have hw2 : 9*g 4 < 17*g 1 := hw.2
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases hB : B4 g
  · have := s4 hB
    exfalso
    linarith
  · by_cases hhi : 17*g 2 ≤ 9*g 4
    · exfalso
      linarith
    · have hle : 9*g 4 ≤ 15*g 2 := by
        by_contra h
        exact hB ⟨lt_of_not_ge h, lt_of_not_ge hhi⟩
      constructor <;> linarith

/-- x4 in lap 3 at V1: x4 was already past its lap-2 window at V2. -/
theorem rv_V1_x4b_high {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb1 : B1 g)
    (hw : W4b g) : 17*g 2 < 9*g 4 ∧ 23*g 1 < 54 := by
  have ha : 7*g 2 < 9*g 1 := hb1.1
  have hw1 : 23*g 1 < 9*g 4 := hw.1
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  constructor <;> linarith

/-- x6 in (79g1, 81g1) at V1 under the V1 selector: x6 was below lap 10 at V2. -/
theorem rv_V1_x6a_low {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb1 : B1 g)
    (s6 : B6 g → 9*g 1 ≤ g 6) (hw : W6a g) : 9*g 6 ≤ 79*g 2 := by
  have hlt : g 1 < g 2 := hb1.2
  have hw2 : 9*g 6 < 81*g 1 := hw.2
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_contra h
  by_cases hB : B6 g
  · have := s6 hB
    linarith
  · have hhi : 81*g 2 ≤ 9*g 6 := by
      by_contra hh
      exact hB ⟨lt_of_not_ge h, lt_of_not_ge hh⟩
    linarith

#print axioms rv_V1_clear_core
#print axioms rv_V1_x3_clear
#print axioms rv_V1_x4_clear
#print axioms rv_V1_x5_clear
#print axioms rv_V1_x6_clear
#print axioms rv_V1_step_fixed
#print axioms rv_V1_x4a_tie
#print axioms rv_V1_x4b_high
#print axioms rv_V1_x6a_low

end N8Review.ClaudeRoot1RollingV1Landing
