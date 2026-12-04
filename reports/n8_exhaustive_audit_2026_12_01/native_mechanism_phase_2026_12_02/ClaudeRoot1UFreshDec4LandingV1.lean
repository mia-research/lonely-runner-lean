import ClaudeRoot1UFreshDec4PhaseV1

/-!
Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

Landing after the fresh x1 return, on the actual context `UFCtx`
(derived by `uf_ctx` from the actual history). The cascade from 9/g1 follows
the native opening chain, a sub-word of 25/g5 → 17/g3 → 105/g6:
  * 9/g1: fixed, or → 105/g6 (x6 lap 13 in way), or → 17/g3 (x3 in way,
    x6 lap 13 not), or → 25/g5 (x5 in way, x3 and x6 lap 13 not).
  * 25/g5 → 17/g3 (x3 sole blocker, reading in (15,17)).
  * 17/g3 → 105/g6 (x6 sole blocker, reading in (103,105)).
  * 105/g6 fixed whenever 9g6 ≤ 105g1, which every route supplies
    from the forward order of its own openings.
Result: `uf_fresh_landing_fixes : CascadeFixes (readings g) (9/g1/8)` on the
whole actual branch. No clock, budget, coverage or assumed fixed point.
-/

namespace N8Review.ClaudeRoot1UFreshLanding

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
open N8Review.ClaudeRoot1UEntry
open N8Review.ClaudeRoot1UFresh

/-- 105/g6 is fixed when 9g6 ≤ 105g1. -/
theorem uf_105_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (h : 9*g 6 ≤ 105*g 1) :
    step (readings g) (105/g 6/8) = 105/g 6/8 := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 6 := by linarith
  apply parent_step_eq_of_clear (R := 105/g 6)
  intro i
  apply not_lt_of_ge
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(105/g 6/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(105/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(105/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(105/g 6/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(105/g 6/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(105/g 6/8))
    apply ratio_clear hq 3 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(105/g 6/8))
    apply ratio_clear hq 13 <;> norm_num <;> linarith

/-- At 17/g3 (reached forward from 9/g1: 9g3 ≤ 17g1) all readers but x6 clear. -/
theorem uf_17_clear_except6 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (h : 9*g 3 ≤ 17*g 1) (i : Fin 7) (hi : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(17/g 3/8)) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 3 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(17/g 3/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(17/g 3/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(17/g 3/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(17/g 3/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(17/g 3/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(17/g 3/8))
    apply ratio_clear hq 3 <;> norm_num <;> linarith
  · exact (hi rfl).elim

/-- 17/g3 → 105/g6: x6 reading 17g6/g3 ∈ (103, 105) (W: 17·55/9 > 103;
`uf_derived`: 17g6 < 105g3) is the sole blocker. -/
theorem uf_17_move {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (h : 9*g 3 ≤ 17*g 1) :
    IsMove (readings g) (17/g 3/8) (105/g 6/8) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 3 := by linarith
  have hz := ratio_phase (d := g 6) (C := 17) (q := g 3) hq 13
    (by norm_num; linarith) (by norm_num; linarith)
  have hopen : nextOpening (g 6) (17/g 3/8) = 105/g 6/8 := by
    calc nextOpening (g 6) (17/g 3/8) = (((13:ℤ):ℝ)+1/8)/g 6 := hz.2
         _ = 105/g 6/8 := by ring
  have hrest := uf_17_clear_except6 hp0 hc0 h
  apply parent_move_of_unique_blocker (R := 17/g 3) (T := 105/g 6) 6 hz.1 ?_ hopen
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi6 : i = 6
  · subst i
    exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (hrest i hi6)) hw).elim

/-- At 25/g5 (reached forward from 9/g1: 9g5 ≤ 25g1) all readers but x3 clear. -/
theorem uf_25_clear_except3 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (h : 9*g 5 ≤ 25*g 1) (i : Fin 7) (hi : i ≠ 3) :
    (1/8:ℝ) ≤ distInt (g i*(25/g 5/8)) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 5 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(25/g 5/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(25/g 5/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(25/g 5/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · exact (hi rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 4*(25/g 5/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(25/g 5/8))
    apply ratio_clear hq 3 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(25/g 5/8))
    apply ratio_clear hq 11 <;> norm_num <;> linarith

/-- 25/g5 → 17/g3: x3 reading 25g3/g5 ∈ (15, 17) (25·49/81 > 15;
25g3 < 17g5) is the sole blocker. -/
theorem uf_25_move {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (h : 9*g 5 ≤ 25*g 1) :
    IsMove (readings g) (25/g 5/8) (17/g 3/8) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 5 := by linarith
  have hz := ratio_phase (d := g 3) (C := 25) (q := g 5) hq 2
    (by norm_num; linarith) (by norm_num; linarith)
  have hopen : nextOpening (g 3) (25/g 5/8) = 17/g 3/8 := by
    calc nextOpening (g 3) (25/g 5/8) = (((2:ℤ):ℝ)+1/8)/g 3 := hz.2
         _ = 17/g 3/8 := by ring
  have hrest := uf_25_clear_except3 hp0 hc0 h
  apply parent_move_of_unique_blocker (R := 25/g 5) (T := 17/g 3) 3 hz.1 ?_ hopen
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi3 : i = 3
  · subst i
    exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (hrest i hi3)) hw).elim

/-- 9/g1 → 105/g6 when x6 is in lap 13: 105/g6 is the latest opening. -/
theorem uf_V1_move_105 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (a : 103*g 1 < 9*g 6) (b : 9*g 6 < 105*g 1) :
    IsMove (readings g) (9/g 1/8) (105/g 6/8) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  have h3p : (0:ℝ) < g 3 := by linarith
  have h5p : (0:ℝ) < g 5 := by linarith
  have h6p : (0:ℝ) < g 6 := by linarith
  have hz := ratio_phase (d := g 6) (C := 9) (q := g 1) hq 13
    (by norm_num; linarith) (by norm_num; linarith)
  have hopen : nextOpening (g 6) (9/g 1/8) = 105/g 6/8 := by
    calc nextOpening (g 6) (9/g 1/8) = (((13:ℤ):ℝ)+1/8)/g 6 := hz.2
         _ = 105/g 6/8 := by ring
  apply parent_move_of_latest_candidate (R := 9/g 1) (T := 105/g 6) 6 hz.1 ?_ hopen
  apply uf_V1_next_le hp0 hc0
  · intro _ _
    rw [div_le_div_iff₀ h3p h6p]
    linarith
  · intro _ _
    rw [div_le_div_iff₀ h5p h6p]
    linarith
  · intro _ _
    exact div_le_div_of_nonneg_right (by norm_num) h6p.le
  · intro _ _
    exact div_le_div_of_nonneg_right (by norm_num) h6p.le
  · intro _ _
    exact le_refl _

/-- 9/g1 → 17/g3 when x3 is in way and x6 is not in lap 13. -/
theorem uf_V1_move_17 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (a : 15*g 1 < 9*g 3) (b : 9*g 3 < 17*g 1)
    (n6 : ¬ (103*g 1 < 9*g 6 ∧ 9*g 6 < 105*g 1)) :
    IsMove (readings g) (9/g 1/8) (17/g 3/8) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  have h3p : (0:ℝ) < g 3 := by linarith
  have h5p : (0:ℝ) < g 5 := by linarith
  have h6p : (0:ℝ) < g 6 := by linarith
  have hz := ratio_phase (d := g 3) (C := 9) (q := g 1) hq 2
    (by norm_num; linarith) (by norm_num; linarith)
  have hopen : nextOpening (g 3) (9/g 1/8) = 17/g 3/8 := by
    calc nextOpening (g 3) (9/g 1/8) = (((2:ℤ):ℝ)+1/8)/g 3 := hz.2
         _ = 17/g 3/8 := by ring
  apply parent_move_of_latest_candidate (R := 9/g 1) (T := 17/g 3) 3 hz.1 ?_ hopen
  apply uf_V1_next_le hp0 hc0
  · intro _ _
    exact le_refl _
  · intro _ _
    rw [div_le_div_iff₀ h5p h3p]
    linarith
  · intro _ _
    rw [div_le_div_iff₀ h6p h3p]
    linarith
  · intro _ _
    rw [div_le_div_iff₀ h6p h3p]
    linarith
  · intro x y
    exact (n6 ⟨x, y⟩).elim

/-- 9/g1 → 25/g5 when x5 is in way, x3 is not, and x6 is not in lap 13. -/
theorem uf_V1_move_25 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (a : 23*g 1 < 9*g 5) (b : 9*g 5 < 25*g 1)
    (n3 : ¬ (15*g 1 < 9*g 3 ∧ 9*g 3 < 17*g 1))
    (n6 : ¬ (103*g 1 < 9*g 6 ∧ 9*g 6 < 105*g 1)) :
    IsMove (readings g) (9/g 1/8) (25/g 5/8) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp0 hc0
  obtain ⟨c5, cE, cA, c34, cW1, cW2, cU, c2Y, c2U, c1U, cB, c12⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 1 := by linarith
  have h5p : (0:ℝ) < g 5 := by linarith
  have h6p : (0:ℝ) < g 6 := by linarith
  have hz := ratio_phase (d := g 5) (C := 9) (q := g 1) hq 3
    (by norm_num; linarith) (by norm_num; linarith)
  have hopen : nextOpening (g 5) (9/g 1/8) = 25/g 5/8 := by
    calc nextOpening (g 5) (9/g 1/8) = (((3:ℤ):ℝ)+1/8)/g 5 := hz.2
         _ = 25/g 5/8 := by ring
  apply parent_move_of_latest_candidate (R := 9/g 1) (T := 25/g 5) 5 hz.1 ?_ hopen
  apply uf_V1_next_le hp0 hc0
  · intro x y
    exact (n3 ⟨x, y⟩).elim
  · intro _ _
    exact le_refl _
  · intro _ _
    rw [div_le_div_iff₀ h6p h5p]
    linarith
  · intro x y
    exact (n3 (uf_x6b_forces_x3 hp0 hc0 x y)).elim
  · intro x y
    exact (n6 ⟨x, y⟩).elim

/-- 9/g1 is fixed when x3, x5 and x6 lap 13 are all out of the way. -/
theorem uf_V1_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (n3 : ¬ (15*g 1 < 9*g 3 ∧ 9*g 3 < 17*g 1))
    (n5 : ¬ (23*g 1 < 9*g 5 ∧ 9*g 5 < 25*g 1))
    (n6 : ¬ (103*g 1 < 9*g 6 ∧ 9*g 6 < 105*g 1)) :
    step (readings g) (9/g 1/8) = 9/g 1/8 := by
  apply parent_step_eq_of_clear (R := 9/g 1)
  intro i hw
  by_cases hi3 : i = 3
  · subst i
    obtain ⟨a, b, _⟩ := uf_V1_x3_inway hp hc hw
    exact n3 ⟨a, b⟩
  · by_cases hi5 : i = 5
    · subst i
      obtain ⟨a, b, _⟩ := uf_V1_x5_inway hp hc hw
      exact n5 ⟨a, b⟩
    · by_cases hi6 : i = 6
      · subst i
        rcases uf_V1_x6_inway hp hc hw with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩
        · exact n5 (uf_x6a_forces_x5 hp hc a b)
        · exact n3 (uf_x6b_forces_x3 hp hc a b)
        · exact n6 ⟨a, b⟩
      · exact (not_lt_of_ge (uf_V1_core hp hc i hi3 hi5 hi6)) hw

/-- From 17/g3 (forward order 9g3 ≤ 17g1): 17/g3 → 105/g6, fixed. -/
theorem uf_fixes_17 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (h : 9*g 3 ≤ 17*g 1) : CascadeFixes (readings g) (17/g 3/8) := by
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp hc
  have h105 : 9*g 6 ≤ 105*g 1 := by linarith
  exact fixes_after_one_move
    (parent_step_eq_of_move (R := 17/g 3) (T := 105/g 6) (uf_17_move hp hc h))
    (uf_105_fixed hp hc h105)

/-- From 25/g5 (forward order 9g5 ≤ 25g1): 25/g5 → 17/g3 → 105/g6, fixed. -/
theorem uf_fixes_25 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g)
    (h : 9*g 5 ≤ 25*g 1) : CascadeFixes (readings g) (25/g 5/8) := by
  obtain ⟨d1, d2, d3, d4⟩ := uf_derived hp hc
  have h17 : 9*g 3 ≤ 17*g 1 := by linarith
  exact rn_fixes_of_step
    (parent_step_eq_of_move (R := 25/g 5) (T := 17/g 3) (uf_25_move hp hc h))
    (uf_fixes_17 hp hc h17)

/-- The cascade from 9/g1 fixes on the whole actual context. -/
theorem uf_fixes_V1 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : UFCtx g) :
    CascadeFixes (readings g) (9/g 1/8) := by
  by_cases c6 : 103*g 1 < 9*g 6 ∧ 9*g 6 < 105*g 1
  · exact fixes_after_one_move
      (parent_step_eq_of_move (R := 9/g 1) (T := 105/g 6)
        (uf_V1_move_105 hp hc c6.1 c6.2))
      (uf_105_fixed hp hc c6.2.le)
  · by_cases c3 : 15*g 1 < 9*g 3 ∧ 9*g 3 < 17*g 1
    · exact rn_fixes_of_step
        (parent_step_eq_of_move (R := 9/g 1) (T := 17/g 3)
          (uf_V1_move_17 hp hc c3.1 c3.2 c6))
        (uf_fixes_17 hp hc c3.2.le)
    · by_cases c5 : 23*g 1 < 9*g 5 ∧ 9*g 5 < 25*g 1
      · exact rn_fixes_of_step
          (parent_step_eq_of_move (R := 9/g 1) (T := 25/g 5)
            (uf_V1_move_25 hp hc c5.1 c5.2 c3 c6))
          (uf_fixes_25 hp hc c5.2.le)
      · exact fixes_after_zero_moves (uf_V1_fixed hp hc c3 c5 c6)

/-- The fresh-x1 landing, from the actual history only. -/
theorem uf_fresh_landing_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hE : YEntry g) (hU : 63*g 5 < 17*g 6)
    (h2Y : 17*g 2 ≤ 7*g 5) (h2U : 7*g 6 < 65*g 2) (h1U : 65*g 1 ≤ 7*g 6)
    (hB1 : 7*g 2 < 9*g 1 ∧ g 1 < g 2) :
    CascadeFixes (readings g) (9/g 1/8) :=
  uf_fixes_V1 hp (uf_ctx hp hR hE hU h2Y h2U h1U hB1)

/-- Adapter for the band worker's V2 selector: if V2 moves to 9/g1, the
cascade from V2 fixes. The move itself is NOT proved here. -/
theorem uf_V2_fixes_of_move {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hE : YEntry g) (hU : 63*g 5 < 17*g 6)
    (h2Y : 17*g 2 ≤ 7*g 5) (h2U : 7*g 6 < 65*g 2) (h1U : 65*g 1 ≤ 7*g 6)
    (hB1 : 7*g 2 < 9*g 1 ∧ g 1 < g 2)
    (hm : IsMove (readings g) (9/g 2/8) (9/g 1/8)) :
    CascadeFixes (readings g) (9/g 2/8) :=
  rn_fixes_of_step (parent_step_eq_of_move (R := 9/g 2) (T := 9/g 1) hm)
    (uf_fresh_landing_fixes hp hR hE hU h2Y h2U h1U hB1)

#print axioms uf_105_fixed
#print axioms uf_17_clear_except6
#print axioms uf_17_move
#print axioms uf_25_clear_except3
#print axioms uf_25_move
#print axioms uf_V1_move_105
#print axioms uf_V1_move_17
#print axioms uf_V1_move_25
#print axioms uf_V1_fixed
#print axioms uf_fixes_17
#print axioms uf_fixes_25
#print axioms uf_fixes_V1
#print axioms uf_fresh_landing_fixes
#print axioms uf_V2_fixes_of_move

end N8Review.ClaudeRoot1UFreshLanding
