import Root1USlowReturnRollingDec3V2

/-!
Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

First Y slow return: Root1Domain, ReachesX, YEntry, x1 active at Y
(`h1 : 7g5 < 17g1`). [L] `rn_Y_move_to_V1` gives Y = 17/g5 → 9/g1.

Entry pruning (`ys_entry`), from the full actual history:
  * Z entry: excluded ([L] `rn_Z_entry_no_slow` with d = g1 against h1).
  * W entry: G route excluded (385g3 < 63g6 < 369g3); F with A-direct
    excluded (2695g3 < 441g6 < 2673g3). So W ⇒ A-direct ∧ E. U is not used.
  * X5 entry: E with A-direct excluded (735g5 < 1215g3 < 729g5). So X5 ⇒
    G route (with E or F), or A-direct with F.

At 9/g1 (reading 9gi/g1), for every actual entry:
  * x0, x1, x2, x3, x5 clear (`ys_V1_core`; x3 from [L] `rn_slow_x3_face`).
  * x4 in way only in (15,17), opening 17/g4 (`ys_V1_x4_inway`).
  * x6 in way only in (79,81), opening 81/g6 (`ys_V1_x6_inway`).
  * neither in way: fixed, by [L] `rn_V1_step_fixed` (`ys_V1_fixed`).
Closed faces are clear; ties are non-strict.
-/

namespace N8Review.ClaudeRoot1YSlow1

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1NextTailV2
open N8Review.Root1Cell0RollingDec3V2
open N8Review.Root1USlowReturnRollingDec3V2

/-- Actual entry for the first Y slow return: W with A-direct and E; or X5
on the G route; or X5 with A-direct and F. -/
theorem ys_entry {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hE : YEntry g) (h1 : 7*g 5 < 17*g 1) :
    (55*g 3 < 9*g 6 ∧ 9*g 6 < 57*g 3 ∧ 57*g 5 < 17*g 6 ∧
      7*g 4 < 9*g 3 ∧ g 3 < g 4 ∧ 7*g 5 < 9*g 4) ∨
    (15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3 ∧
      (39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4 ∧ 7*g 6 < 41*g 3) ∧ AReached g) ∨
    (15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3 ∧
      (31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5 ∧ 7*g 6 < 33*g 4) ∧
      7*g 4 < 9*g 3 ∧ g 3 < g 4) := by
  have hp0 := hp
  have h1u : g 1 ≤ 3 := hp0.2.2.1
  obtain ⟨h7, hA, hroute⟩ := hR
  rcases hE with ⟨h5, _⟩ | ⟨_, _, hz⟩ | ⟨hW, _, hw5⟩
  · have x1 : 15*g 3 < 9*g 5 := h5.1
    have x2 : 9*g 5 < 17*g 3 := h5.2
    rcases hroute with ⟨r1, r2⟩ | hG
    · rcases hA with hEg | ⟨f1, f2, f3⟩
      · exfalso
        rcases hp with ⟨h0,h1l,h1u',h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
        linarith
      · exact Or.inr (Or.inr ⟨x1, x2, ⟨f1, f2, f3⟩, r1, r2⟩)
    · exact Or.inr (Or.inl ⟨x1, x2, hG, hA⟩)
  · exfalso
    have hn : 17*g 1 ≤ 7*g 5 := rn_Z_entry_no_slow hp0 hz h1u
    linarith
  · have w1 : 55*g 3 < 9*g 6 := hW.1
    have w2 : 9*g 6 < 57*g 3 := hW.2
    rcases hp with ⟨h0,h1l,h1u',h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
    rcases hroute with ⟨r1, r2⟩ | ⟨q1, q2, q3⟩
    · rcases hA with hEg | ⟨f1, f2, f3⟩
      · exact Or.inl ⟨w1, w2, hw5, r1, r2, hEg⟩
      · exfalso
        linarith
    · exfalso
      linarith

/-- At 9/g1 the readers x0, x1, x2, x3, x5 are clear. -/
theorem ys_V1_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h1 : 7*g 5 < 17*g 1) (i : Fin 7) (hi4 : i ≠ 4) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 1/8)) := by
  have hp0 := hp
  have hx3 : 9*g 3 ≤ 15*g 1 := rn_slow_x3_face hp0 hE hp0.2.2.1 h1
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 1/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 1/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 1/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 1/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · exact (hi4 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 1/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · exact (hi6 rfl).elim

/-- x4 at 9/g1: reading in [15, 23]; in way only in (15,17), opening 17/g4. -/
theorem ys_V1_x4_inway {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h1 : 7*g 5 < 17*g 1) (hw : InWay (g 4) (9/g 1/8)) :
    15*g 1 < 9*g 4 ∧ 9*g 4 < 17*g 1 ∧
    nextOpening (g 4) (9/g 1/8) = 17/g 4/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  have hlo : 9*g 1 ≤ 9*g 4 := by linarith
  have hhi : 9*g 4 ≤ 23*g 1 := by linarith
  by_cases a : 9*g 4 ≤ 15*g 1
  · exfalso
    have hcl : (1/8:ℝ) ≤ distInt (g 4*(9/g 1/8)) := by
      apply ratio_clear hq 1 <;> norm_num <;> linarith
    exact (not_lt_of_ge hcl) hw
  · by_cases b : 17*g 1 ≤ 9*g 4
    · exfalso
      have hcl : (1/8:ℝ) ≤ distInt (g 4*(9/g 1/8)) := by
        apply ratio_clear hq 2 <;> norm_num <;> linarith
      exact (not_lt_of_ge hcl) hw
    · have a' : 15*g 1 < 9*g 4 := lt_of_not_ge a
      have b' : 9*g 4 < 17*g 1 := lt_of_not_ge b
      have hz := ratio_phase (d := g 4) (C := 9) (q := g 1) hq 2
        (by norm_num; linarith) (by norm_num; linarith)
      refine ⟨a', b', ?_⟩
      calc nextOpening (g 4) (9/g 1/8) = (((2:ℤ):ℝ)+1/8)/g 4 := hz.2
           _ = 17/g 4/8 := by ring

/-- x6 at 9/g1: reading in [73, 87]; in way only in (79,81), opening 81/g6. -/
theorem ys_V1_x6_inway {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h1 : 7*g 5 < 17*g 1) (hw : InWay (g 6) (9/g 1/8)) :
    79*g 1 < 9*g 6 ∧ 9*g 6 < 81*g 1 ∧
    nextOpening (g 6) (9/g 1/8) = 81/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  have hlo : 73*g 1 ≤ 9*g 6 := by linarith
  have hhi : 9*g 6 ≤ 87*g 1 := by linarith
  by_cases a : 9*g 6 ≤ 79*g 1
  · exfalso
    have hcl : (1/8:ℝ) ≤ distInt (g 6*(9/g 1/8)) := by
      apply ratio_clear hq 9 <;> norm_num <;> linarith
    exact (not_lt_of_ge hcl) hw
  · by_cases b : 81*g 1 ≤ 9*g 6
    · exfalso
      have hcl : (1/8:ℝ) ≤ distInt (g 6*(9/g 1/8)) := by
        apply ratio_clear hq 10 <;> norm_num <;> linarith
      exact (not_lt_of_ge hcl) hw
    · have a' : 79*g 1 < 9*g 6 := lt_of_not_ge a
      have b' : 9*g 6 < 81*g 1 := lt_of_not_ge b
      have hz := ratio_phase (d := g 6) (C := 9) (q := g 1) hq 10
        (by norm_num; linarith) (by norm_num; linarith)
      refine ⟨a', b', ?_⟩
      calc nextOpening (g 6) (9/g 1/8) = (((10:ℤ):ℝ)+1/8)/g 6 := hz.2
           _ = 81/g 6/8 := by ring

/-- Latest-opening bound at 9/g1 from the two possible windows. -/
theorem ys_V1_next_le {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h1 : 7*g 5 < 17*g 1) {T : ℝ}
    (h4 : 15*g 1 < 9*g 4 → 9*g 4 < 17*g 1 → 17/g 4 ≤ T)
    (h6 : 79*g 1 < 9*g 6 → 9*g 6 < 81*g 1 → 81/g 6 ≤ T) :
    ∀ d ∈ readings g, InWay d (9/g 1/8) → nextOpening d (9/g 1/8) ≤ T/8 := by
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  by_cases hi4 : i = 4
  · subst i
    obtain ⟨a, b, hn⟩ := ys_V1_x4_inway hp h1 hw
    rw [hn]
    exact div_le_div_of_nonneg_right (h4 a b) (by norm_num)
  · by_cases hi6 : i = 6
    · subst i
      obtain ⟨a, b, hn⟩ := ys_V1_x6_inway hp h1 hw
      rw [hn]
      exact div_le_div_of_nonneg_right (h6 a b) (by norm_num)
    · exact ((not_lt_of_ge (ys_V1_core hp hE h1 i hi4 hi6)) hw).elim

/-- 9/g1 fixed when x4 and x6 are out of their windows: the paid
`rn_V1_step_fixed`, with its x3 face from the paid `rn_slow_x3_face`. -/
theorem ys_V1_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h1 : 7*g 5 < 17*g 1)
    (n4 : ¬ (15*g 1 < 9*g 4 ∧ 9*g 4 < 17*g 1))
    (n6 : ¬ (79*g 1 < 9*g 6 ∧ 9*g 6 < 81*g 1)) :
    step (readings g) (9/g 1/8) = 9/g 1/8 := by
  have hV : VClear1 g := by
    unfold VClear1
    exact ⟨rn_slow_x3_face hp hE hp.2.2.1 h1, n4, n6⟩
  exact rn_V1_step_fixed hp h1 hV

/-- 9/g1 → 81/g6 when x6 is in way and 81/g6 is the latest opening. -/
theorem ys_V1_move_81 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h1 : 7*g 5 < 17*g 1) (a : 79*g 1 < 9*g 6) (b : 9*g 6 < 81*g 1)
    (h4 : 15*g 1 < 9*g 4 → 9*g 4 < 17*g 1 → 17*g 6 ≤ 81*g 4) :
    IsMove (readings g) (9/g 1/8) (81/g 6/8) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  have h4p : (0:ℝ) < g 4 := by linarith
  have h6p : (0:ℝ) < g 6 := by linarith
  have hz := ratio_phase (d := g 6) (C := 9) (q := g 1) hq 10
    (by norm_num; linarith) (by norm_num; linarith)
  have hopen : nextOpening (g 6) (9/g 1/8) = 81/g 6/8 := by
    calc nextOpening (g 6) (9/g 1/8) = (((10:ℤ):ℝ)+1/8)/g 6 := hz.2
         _ = 81/g 6/8 := by ring
  apply parent_move_of_latest_candidate (R := 9/g 1) (T := 81/g 6) 6 hz.1 ?_ hopen
  apply ys_V1_next_le hp0 hE h1
  · intro x y
    rw [div_le_div_iff₀ h4p h6p]
    linarith [h4 x y]
  · intro _ _
    exact le_refl _

/-- 9/g1 → 17/g4 when x4 is in way and 17/g4 is the latest opening. -/
theorem ys_V1_move_17 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h1 : 7*g 5 < 17*g 1) (a : 15*g 1 < 9*g 4) (b : 9*g 4 < 17*g 1)
    (h6 : 79*g 1 < 9*g 6 → 9*g 6 < 81*g 1 → 81*g 4 ≤ 17*g 6) :
    IsMove (readings g) (9/g 1/8) (17/g 4/8) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  have h4p : (0:ℝ) < g 4 := by linarith
  have h6p : (0:ℝ) < g 6 := by linarith
  have hz := ratio_phase (d := g 4) (C := 9) (q := g 1) hq 2
    (by norm_num; linarith) (by norm_num; linarith)
  have hopen : nextOpening (g 4) (9/g 1/8) = 17/g 4/8 := by
    calc nextOpening (g 4) (9/g 1/8) = (((2:ℤ):ℝ)+1/8)/g 4 := hz.2
         _ = 17/g 4/8 := by ring
  apply parent_move_of_latest_candidate (R := 9/g 1) (T := 17/g 4) 4 hz.1 ?_ hopen
  apply ys_V1_next_le hp0 hE h1
  · intro _ _
    exact le_refl _
  · intro x y
    rw [div_le_div_iff₀ h6p h4p]
    linarith [h6 x y]

#print axioms ys_entry
#print axioms ys_V1_core
#print axioms ys_V1_x4_inway
#print axioms ys_V1_x6_inway
#print axioms ys_V1_next_le
#print axioms ys_V1_fixed
#print axioms ys_V1_move_81
#print axioms ys_V1_move_17

end N8Review.ClaudeRoot1YSlow1
