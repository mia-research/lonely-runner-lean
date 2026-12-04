import ClaudeRoot1NextDec3ReachabilityV2

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, task RW2-ROOT1-RETURNS). NOT compiled
here; root owns the compiler.

V2 = 9/g2 (scaled R; time R/8), reached from Y = 17/g5 when x1 is clear at Y
(17g1 ≤ 7g5) and x2 is blocked at Y (7g5 < 17g2). Hypotheses used here:
`h2 : 7g5 < 17g2` (gives g2 > 49/17) and the x3 face `h3f : 9g3 ≤ 15g2`
(accepted `rn_slow_x3_face` at d = g2 supplies it under `YEntry`).

Readers at V2 (reading 9gi/g2):
  x0, x2, x3, x5 clear (laps 0, 1, 1, 2);
  x1 blocked iff 7g2 < 9g1 ∧ g1 < g2 (lap 1), opening 9/g1;
     g1 = g2 gives reading exactly 9: clear (closed face kept);
  x4 blocked iff 15g2 < 9g4 < 17g2 (lap 2), opening 17/g4;
  x6 blocked iff 79g2 < 9g6 < 81g2 (lap 10), opening 81/g6.
Selector (latest active opening, ties kept as non-strict comparisons):
  V1 = 9/g1 vs 17/g4 : 17g1 ≤ 9g4;  V1 vs 81/g6 : 9g1 ≤ g6;
  17/g4 vs 81/g6 : 81g4 ≤ 17g6.
-/

namespace N8Review.ClaudeRoot1RollingV2Phase

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover

def B1 (g : Fin 7 → ℝ) : Prop := 7*g 2 < 9*g 1 ∧ g 1 < g 2
def B4 (g : Fin 7 → ℝ) : Prop := 15*g 2 < 9*g 4 ∧ 9*g 4 < 17*g 2
def B6 (g : Fin 7 → ℝ) : Prop := 79*g 2 < 9*g 6 ∧ 9*g 6 < 81*g 2

theorem rv_V2_clear_core {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (h3f : 9*g 3 ≤ 15*g 2) (i : Fin 7)
    (hi1 : i ≠ 1) (hi4 : i ≠ 4) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 2/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 2 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 2/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi1 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 2/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 2/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · exact (hi4 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 2/8))
    apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · exact (hi6 rfl).elim

theorem rv_V2_x1_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) (hn : ¬ B1 g) :
    (1/8:ℝ) ≤ distInt (g 1*(9/g 2/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 2 := by linarith
  by_cases h : 9*g 1 ≤ 7*g 2
  · apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · have he : g 1 = g 2 := by
      apply le_antisymm h12
      by_contra h'
      exact hn ⟨lt_of_not_ge h, lt_of_not_ge h'⟩
    apply ratio_clear hpos 1 <;> norm_num <;> linarith

theorem rv_V2_x1_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (h : B1 g) :
    InWay (g 1) (9/g 2/8) ∧ nextOpening (g 1) (9/g 2/8) = 9/g 1/8 := by
  obtain ⟨ha, hb⟩ := h
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 1) (C := 9) (q := g 2)
    (by linarith : (0:ℝ)<g 2) 1 (by norm_num <;> linarith) (by norm_num <;> linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 1) (9/g 2/8) = (((1:ℤ):ℝ)+1/8)/g 1 := hh.2
       _ = 9/g 1/8 := by ring

theorem rv_V2_x4_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (hn : ¬ B4 g) :
    (1/8:ℝ) ≤ distInt (g 4*(9/g 2/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 2 := by linarith
  by_cases hle : 9*g 4 ≤ 15*g 2
  · apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · have hhi : 17*g 2 ≤ 9*g 4 := by
      by_contra hh
      exact hn ⟨lt_of_not_ge hle, lt_of_not_ge hh⟩
    apply ratio_clear hpos 2 <;> norm_num <;> linarith

theorem rv_V2_x4_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (h : B4 g) :
    InWay (g 4) (9/g 2/8) ∧ nextOpening (g 4) (9/g 2/8) = 17/g 4/8 := by
  obtain ⟨ha, hb⟩ := h
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 4) (C := 9) (q := g 2)
    (by linarith : (0:ℝ)<g 2) 2 (by norm_num <;> linarith) (by norm_num <;> linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 4) (9/g 2/8) = (((2:ℤ):ℝ)+1/8)/g 4 := hh.2
       _ = 17/g 4/8 := by ring

theorem rv_V2_x6_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (hn : ¬ B6 g) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 2/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 2 := by linarith
  by_cases hle : 9*g 6 ≤ 79*g 2
  · apply ratio_clear hpos 9 <;> norm_num <;> linarith
  · have hhi : 81*g 2 ≤ 9*g 6 := by
      by_contra hh
      exact hn ⟨lt_of_not_ge hle, lt_of_not_ge hh⟩
    apply ratio_clear hpos 10 <;> norm_num <;> linarith

theorem rv_V2_x6_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (h : B6 g) :
    InWay (g 6) (9/g 2/8) ∧ nextOpening (g 6) (9/g 2/8) = 81/g 6/8 := by
  obtain ⟨ha, hb⟩ := h
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 6) (C := 9) (q := g 2)
    (by linarith : (0:ℝ)<g 2) 10 (by norm_num <;> linarith) (by norm_num <;> linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 6) (9/g 2/8) = (((10:ℤ):ℝ)+1/8)/g 6 := hh.2
       _ = 81/g 6/8 := by ring

theorem rv_V2_x1_band {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hw : InWay (g 1) (9/g 2/8)) : B1 g := by
  by_contra hn
  exact (not_lt_of_ge (rv_V2_x1_clear hp hn)) hw

theorem rv_V2_x4_band {g : Fin 7 → ℝ} (hp : Root1Domain g) (h2 : 7*g 5 < 17*g 2)
    (hw : InWay (g 4) (9/g 2/8)) : B4 g := by
  by_contra hn
  exact (not_lt_of_ge (rv_V2_x4_clear hp h2 hn)) hw

theorem rv_V2_x6_band {g : Fin 7 → ℝ} (hp : Root1Domain g) (h2 : 7*g 5 < 17*g 2)
    (hw : InWay (g 6) (9/g 2/8)) : B6 g := by
  by_contra hn
  exact (not_lt_of_ge (rv_V2_x6_clear hp h2 hn)) hw

/-- All three candidates clear: V2 is fixed. -/
theorem rv_V2_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 5 < 17*g 2) (h3f : 9*g 3 ≤ 15*g 2)
    (n1 : ¬ B1 g) (n4 : ¬ B4 g) (n6 : ¬ B6 g) :
    step (readings g) (9/g 2/8) = 9/g 2/8 := by
  apply parent_step_eq_of_clear (R := 9/g 2)
  intro i
  apply not_lt_of_ge
  by_cases hi1 : i = 1
  · subst i; exact rv_V2_x1_clear hp n1
  · by_cases hi4 : i = 4
    · subst i; exact rv_V2_x4_clear hp h2 n4
    · by_cases hi6 : i = 6
      · subst i; exact rv_V2_x6_clear hp h2 n6
      · exact rv_V2_clear_core hp h2 h3f i hi1 hi4 hi6

#print axioms rv_V2_clear_core
#print axioms rv_V2_x1_clear
#print axioms rv_V2_x1_phase
#print axioms rv_V2_x4_clear
#print axioms rv_V2_x4_phase
#print axioms rv_V2_x6_clear
#print axioms rv_V2_x6_phase
#print axioms rv_V2_x1_band
#print axioms rv_V2_x4_band
#print axioms rv_V2_x6_band
#print axioms rv_V2_step_fixed

end N8Review.ClaudeRoot1RollingV2Phase
