import ClaudeRoot1YSlow1Dec4PhaseV1

/-!
Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

First Y slow return, X5 entry with the A-direct route and F (context
`YSXFA`, derived by `ys_entry`). Native opening chain, every instant an
actual selected opening:
  * 9/g1 → 81/g6 (x6 in (79,81)), else → 17/g4 (x4 in (15,17)), else fixed.
    On F, 17/g4 < 81/g6 (17g6 < 561g4/7).
  * 17/g4 → 25/g5 (x5 in (23,25)), else → 81/g6 (x6 in (79,81)), else
    fixed. 81/g6 < 25/g5 (81g5 < 25g6 from F).
  * 81/g6 → 25/g5 (x5 in (23,25)), else fixed.
  * 25/g5 → 89/g6 (x6 in (87,89)), else fixed. x3 clear (15g3 < 9g5).
  * 89/g6 → 17/g3 (x3 in (15,17)), else fixed.
  * 17/g3 fixed (x6 in [97,103]).
No clock, budget or coverage; closed faces clear; ties non-strict.
-/

namespace N8Review.ClaudeRoot1YSlow1XFA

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
open N8Review.ClaudeRoot1YSlow1

def YSXFA (g : Fin 7 → ℝ) : Prop :=
  15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3 ∧
  31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5 ∧ 7*g 6 < 33*g 4 ∧
  7*g 4 < 9*g 3 ∧ g 3 < g 4 ∧ 7*g 5 < 17*g 1

/-- Derived: 17g6 < 81g4; 81g5 < 25g6; 1225 < 297g3; 105g3 < 459;
735g4 < 4131; 175 < 33g4. -/
theorem ysxfa_derived {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g) :
    17*g 6 < 81*g 4 ∧ 81*g 5 < 25*g 6 ∧ 1225 < 297*g 3 ∧
    105*g 3 < 459 ∧ 735*g 4 < 4131 ∧ 175 < 33*g 4 := by
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have e4 : 105*g 3 < 459 := by linarith
  exact ⟨by linarith, by linarith, by linarith, e4, by linarith, by linarith⟩

/-! ## 17/g4 -/

theorem ysxfa_17_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (fwd : 9*g 4 ≤ 17*g 1) (i : Fin 7) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(17/g 4/8)) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 4 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(17/g 4/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(17/g 4/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(17/g 4/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(17/g 4/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(17/g 4/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · exact (hi5 rfl).elim
  · exact (hi6 rfl).elim

theorem ysxfa_17_x5_inway {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (hw : InWay (g 5) (17/g 4/8)) :
    23*g 4 < 17*g 5 ∧ nextOpening (g 5) (17/g 4/8) = 25/g 5/8 := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 4 := by linarith
  have hhi : 17*g 5 < 25*g 4 := by linarith
  by_cases a : 17*g 5 ≤ 23*g 4
  · exfalso
    have hcl : (1/8:ℝ) ≤ distInt (g 5*(17/g 4/8)) := by
      apply ratio_clear hq 2 <;> norm_num <;> linarith
    exact (not_lt_of_ge hcl) hw
  · have a' : 23*g 4 < 17*g 5 := lt_of_not_ge a
    have hz := ratio_phase (d := g 5) (C := 17) (q := g 4) hq 3
      (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨a', ?_⟩
    calc nextOpening (g 5) (17/g 4/8) = (((3:ℤ):ℝ)+1/8)/g 5 := hz.2
         _ = 25/g 5/8 := by ring

theorem ysxfa_17_x6_inway {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (hw : InWay (g 6) (17/g 4/8)) :
    79*g 4 < 17*g 6 ∧ nextOpening (g 6) (17/g 4/8) = 81/g 6/8 := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 4 := by linarith
  have hlo : 73*g 4 ≤ 17*g 6 := by linarith
  by_cases a : 17*g 6 ≤ 79*g 4
  · exfalso
    have hcl : (1/8:ℝ) ≤ distInt (g 6*(17/g 4/8)) := by
      apply ratio_clear hq 9 <;> norm_num <;> linarith
    exact (not_lt_of_ge hcl) hw
  · have a' : 79*g 4 < 17*g 6 := lt_of_not_ge a
    have hz := ratio_phase (d := g 6) (C := 17) (q := g 4) hq 10
      (by norm_num; linarith) (by norm_num; linarith)
    refine ⟨a', ?_⟩
    calc nextOpening (g 6) (17/g 4/8) = (((10:ℤ):ℝ)+1/8)/g 6 := hz.2
         _ = 81/g 6/8 := by ring

theorem ysxfa_17_next_le {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (fwd : 9*g 4 ≤ 17*g 1) {T : ℝ}
    (h5 : 23*g 4 < 17*g 5 → 25/g 5 ≤ T)
    (h6 : 79*g 4 < 17*g 6 → 81/g 6 ≤ T) :
    ∀ d ∈ readings g, InWay d (17/g 4/8) → nextOpening d (17/g 4/8) ≤ T/8 := by
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  by_cases hi5 : i = 5
  · subst i
    obtain ⟨a, hn⟩ := ysxfa_17_x5_inway hp hc hw
    rw [hn]
    exact div_le_div_of_nonneg_right (h5 a) (by norm_num)
  · by_cases hi6 : i = 6
    · subst i
      obtain ⟨a, hn⟩ := ysxfa_17_x6_inway hp hc hw
      rw [hn]
      exact div_le_div_of_nonneg_right (h6 a) (by norm_num)
    · exact ((not_lt_of_ge (ysxfa_17_core hp hc fwd i hi5 hi6)) hw).elim

theorem ysxfa_17_move25 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (fwd : 9*g 4 ≤ 17*g 1) (a : 23*g 4 < 17*g 5) :
    IsMove (readings g) (17/g 4/8) (25/g 5/8) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc0
  rcases hp0 with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 4 := by linarith
  have h5p : (0:ℝ) < g 5 := by linarith
  have h6p : (0:ℝ) < g 6 := by linarith
  have hz := ratio_phase (d := g 5) (C := 17) (q := g 4) hq 3
    (by norm_num; linarith) (by norm_num; linarith)
  have hopen : nextOpening (g 5) (17/g 4/8) = 25/g 5/8 := by
    calc nextOpening (g 5) (17/g 4/8) = (((3:ℤ):ℝ)+1/8)/g 5 := hz.2
         _ = 25/g 5/8 := by ring
  apply parent_move_of_latest_candidate (R := 17/g 4) (T := 25/g 5) 5 hz.1 ?_ hopen
  apply ysxfa_17_next_le hp hc fwd
  · intro _
    exact le_refl _
  · intro _
    rw [div_le_div_iff₀ h6p h5p]
    linarith

theorem ysxfa_17_move81 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (fwd : 9*g 4 ≤ 17*g 1) (n5 : 17*g 5 ≤ 23*g 4) (a : 79*g 4 < 17*g 6) :
    IsMove (readings g) (17/g 4/8) (81/g 6/8) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  rcases hp0 with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 4 := by linarith
  have hz := ratio_phase (d := g 6) (C := 17) (q := g 4) hq 10
    (by norm_num; linarith) (by norm_num; linarith)
  have hopen : nextOpening (g 6) (17/g 4/8) = 81/g 6/8 := by
    calc nextOpening (g 6) (17/g 4/8) = (((10:ℤ):ℝ)+1/8)/g 6 := hz.2
         _ = 81/g 6/8 := by ring
  apply parent_move_of_latest_candidate (R := 17/g 4) (T := 81/g 6) 6 hz.1 ?_ hopen
  apply ysxfa_17_next_le hp hc fwd
  · intro x
    exfalso
    linarith
  · intro _
    exact le_refl _

theorem ysxfa_17_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (fwd : 9*g 4 ≤ 17*g 1) (n5 : 17*g 5 ≤ 23*g 4) (n6 : 17*g 6 ≤ 79*g 4) :
    step (readings g) (17/g 4/8) = 17/g 4/8 := by
  apply parent_step_eq_of_clear (R := 17/g 4)
  intro i hw
  by_cases hi5 : i = 5
  · subst i
    obtain ⟨a, _⟩ := ysxfa_17_x5_inway hp hc hw
    linarith
  · by_cases hi6 : i = 6
    · subst i
      obtain ⟨a, _⟩ := ysxfa_17_x6_inway hp hc hw
      linarith
    · exact (not_lt_of_ge (ysxfa_17_core hp hc fwd i hi5 hi6)) hw

/-! ## 81/g6 -/

theorem ysxfa_81_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (fwd : 9*g 6 ≤ 81*g 1) (i : Fin 7) (hi5 : i ≠ 5) :
    (1/8:ℝ) ≤ distInt (g i*(81/g 6/8)) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 6 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(81/g 6/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(81/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(81/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(81/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(81/g 6/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · exact (hi5 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 6*(81/g 6/8))
    apply ratio_clear hq 10 <;> norm_num <;> linarith

theorem ysxfa_81_x5_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (a : 23*g 6 < 81*g 5) :
    InWay (g 5) (81/g 6/8) ∧ nextOpening (g 5) (81/g 6/8) = 25/g 5/8 := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 6 := by linarith
  have hz := ratio_phase (d := g 5) (C := 81) (q := g 6) hq 3
    (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨hz.1, ?_⟩
  calc nextOpening (g 5) (81/g 6/8) = (((3:ℤ):ℝ)+1/8)/g 5 := hz.2
       _ = 25/g 5/8 := by ring

theorem ysxfa_81_x5_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (n : 81*g 5 ≤ 23*g 6) : (1/8:ℝ) ≤ distInt (g 5*(81/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 6 := by linarith
  apply ratio_clear hq 2 <;> norm_num <;> linarith

theorem ysxfa_81_move25 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (fwd : 9*g 6 ≤ 81*g 1) (a : 23*g 6 < 81*g 5) :
    IsMove (readings g) (81/g 6/8) (25/g 5/8) := by
  have hz := ysxfa_81_x5_phase hp hc a
  have hrest := ysxfa_81_core hp hc fwd
  apply parent_move_of_unique_blocker (R := 81/g 6) (T := 25/g 5) 5 hz.1 ?_ hz.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi5 : i = 5
  · subst i
    exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (hrest i hi5)) hw).elim

theorem ysxfa_81_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (fwd : 9*g 6 ≤ 81*g 1) (n : 81*g 5 ≤ 23*g 6) :
    step (readings g) (81/g 6/8) = 81/g 6/8 := by
  apply parent_step_eq_of_clear (R := 81/g 6)
  intro i
  by_cases hi5 : i = 5
  · subst i
    exact not_lt_of_ge (ysxfa_81_x5_clear hp n)
  · exact not_lt_of_ge (ysxfa_81_core hp hc fwd i hi5)

/-! ## 25/g5 -/

theorem ysxfa_25_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (i : Fin 7) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(25/g 5/8)) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 5 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(25/g 5/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(25/g 5/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(25/g 5/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(25/g 5/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(25/g 5/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(25/g 5/8))
    apply ratio_clear hq 3 <;> norm_num <;> linarith
  · exact (hi6 rfl).elim

theorem ysxfa_25_x6_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (a : 87*g 5 < 25*g 6) (b : 25*g 6 < 89*g 5) :
    InWay (g 6) (25/g 5/8) ∧ nextOpening (g 6) (25/g 5/8) = 89/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 5 := by linarith
  have hz := ratio_phase (d := g 6) (C := 25) (q := g 5) hq 11
    (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨hz.1, ?_⟩
  calc nextOpening (g 6) (25/g 5/8) = (((11:ℤ):ℝ)+1/8)/g 6 := hz.2
       _ = 89/g 6/8 := by ring

theorem ysxfa_25_x6_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (n : ¬ (87*g 5 < 25*g 6 ∧ 25*g 6 < 89*g 5)) :
    (1/8:ℝ) ≤ distInt (g 6*(25/g 5/8)) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 5 := by linarith
  by_cases c : 25*g 6 ≤ 87*g 5
  · apply ratio_clear hq 10 <;> norm_num <;> linarith
  · have c' : 87*g 5 < 25*g 6 := lt_of_not_ge c
    have d : 89*g 5 ≤ 25*g 6 := by
      by_contra hd
      exact n ⟨c', lt_of_not_ge hd⟩
    apply ratio_clear hq 11 <;> norm_num <;> linarith

theorem ysxfa_25_move89 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (a : 87*g 5 < 25*g 6) (b : 25*g 6 < 89*g 5) :
    IsMove (readings g) (25/g 5/8) (89/g 6/8) := by
  have hz := ysxfa_25_x6_phase hp a b
  have hrest := ysxfa_25_core hp hc
  apply parent_move_of_unique_blocker (R := 25/g 5) (T := 89/g 6) 6 hz.1 ?_ hz.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi6 : i = 6
  · subst i
    exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (hrest i hi6)) hw).elim

theorem ysxfa_25_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (n : ¬ (87*g 5 < 25*g 6 ∧ 25*g 6 < 89*g 5)) :
    step (readings g) (25/g 5/8) = 25/g 5/8 := by
  apply parent_step_eq_of_clear (R := 25/g 5)
  intro i
  by_cases hi6 : i = 6
  · subst i
    exact not_lt_of_ge (ysxfa_25_x6_clear hp hc n)
  · exact not_lt_of_ge (ysxfa_25_core hp hc i hi6)

/-! ## 89/g6 -/

theorem ysxfa_89_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (b : 25*g 6 < 89*g 5) (i : Fin 7) (hi3 : i ≠ 3) :
    (1/8:ℝ) ≤ distInt (g i*(89/g 6/8)) := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 6 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(89/g 6/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(89/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(89/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · exact (hi3 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 4*(89/g 6/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(89/g 6/8))
    apply ratio_clear hq 3 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(89/g 6/8))
    apply ratio_clear hq 11 <;> norm_num <;> linarith

/-- x3 at 89/g6 in way: 15g6 < 89g3, and 89g3 < 17g6 because
1305g3 < 783g5 < 225g6 (X5 and the x6 window at 25/g5). -/
theorem ysxfa_89_x3_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (a : 87*g 5 < 25*g 6) (c : 15*g 6 < 89*g 3) :
    InWay (g 3) (89/g 6/8) ∧ nextOpening (g 3) (89/g 6/8) = 17/g 3/8 := by
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 6 := by linarith
  have hz := ratio_phase (d := g 3) (C := 89) (q := g 6) hq 2
    (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨hz.1, ?_⟩
  calc nextOpening (g 3) (89/g 6/8) = (((2:ℤ):ℝ)+1/8)/g 3 := hz.2
       _ = 17/g 3/8 := by ring

theorem ysxfa_89_x3_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (n : 89*g 3 ≤ 15*g 6) : (1/8:ℝ) ≤ distInt (g 3*(89/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 6 := by linarith
  apply ratio_clear hq 1 <;> norm_num <;> linarith

theorem ysxfa_89_move17 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (a : 87*g 5 < 25*g 6) (b : 25*g 6 < 89*g 5) (c : 15*g 6 < 89*g 3) :
    IsMove (readings g) (89/g 6/8) (17/g 3/8) := by
  have hz := ysxfa_89_x3_phase hp hc a c
  have hrest := ysxfa_89_core hp hc b
  apply parent_move_of_unique_blocker (R := 89/g 6) (T := 17/g 3) 3 hz.1 ?_ hz.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi3 : i = 3
  · subst i
    exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (hrest i hi3)) hw).elim

theorem ysxfa_89_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (b : 25*g 6 < 89*g 5) (n : 89*g 3 ≤ 15*g 6) :
    step (readings g) (89/g 6/8) = 89/g 6/8 := by
  apply parent_step_eq_of_clear (R := 89/g 6)
  intro i
  by_cases hi3 : i = 3
  · subst i
    exact not_lt_of_ge (ysxfa_89_x3_clear hp n)
  · exact not_lt_of_ge (ysxfa_89_core hp hc b i hi3)

/-! ## 17/g3 -/

/-- 17/g3 after 89/g6: every reader clear. x6 in [97,103]: 17g6 > 98.6g3
(1305g3 < 225g6) and 17g6 < 100.9g3 (15g6 < 89g3). -/
theorem ysxfa_17g3_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (a : 87*g 5 < 25*g 6) (c : 15*g 6 < 89*g 3) :
    step (readings g) (17/g 3/8) = 17/g 3/8 := by
  have hp0 := hp
  have hc0 := hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp0 hc0
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 3 := by linarith
  apply parent_step_eq_of_clear (R := 17/g 3)
  intro i
  apply not_lt_of_ge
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
  · change (1/8:ℝ) ≤ distInt (g 6*(17/g 3/8))
    apply ratio_clear hq 12 <;> norm_num <;> linarith

/-! ## Cascade fixes, bottom up -/

theorem ysxfa_fixes_89 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (a : 87*g 5 < 25*g 6) (b : 25*g 6 < 89*g 5) :
    CascadeFixes (readings g) (89/g 6/8) := by
  by_cases c : 15*g 6 < 89*g 3
  · exact fixes_after_one_move
      (parent_step_eq_of_move (R := 89/g 6) (T := 17/g 3)
        (ysxfa_89_move17 hp hc a b c))
      (ysxfa_17g3_fixed hp hc a c)
  · exact fixes_after_zero_moves (ysxfa_89_fixed hp hc b (le_of_not_gt c))

theorem ysxfa_fixes_25 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g) :
    CascadeFixes (readings g) (25/g 5/8) := by
  by_cases w : 87*g 5 < 25*g 6 ∧ 25*g 6 < 89*g 5
  · exact rn_fixes_of_step
      (parent_step_eq_of_move (R := 25/g 5) (T := 89/g 6)
        (ysxfa_25_move89 hp hc w.1 w.2))
      (ysxfa_fixes_89 hp hc w.1 w.2)
  · exact fixes_after_zero_moves (ysxfa_25_fixed hp hc w)

theorem ysxfa_fixes_81 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (fwd : 9*g 6 ≤ 81*g 1) : CascadeFixes (readings g) (81/g 6/8) := by
  by_cases w : 23*g 6 < 81*g 5
  · exact rn_fixes_of_step
      (parent_step_eq_of_move (R := 81/g 6) (T := 25/g 5)
        (ysxfa_81_move25 hp hc fwd w))
      (ysxfa_fixes_25 hp hc)
  · exact fixes_after_zero_moves (ysxfa_81_fixed hp hc fwd (le_of_not_gt w))

theorem ysxfa_fixes_17 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXFA g)
    (fwd : 9*g 4 ≤ 17*g 1) : CascadeFixes (readings g) (17/g 4/8) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp hc
  by_cases w5 : 23*g 4 < 17*g 5
  · exact rn_fixes_of_step
      (parent_step_eq_of_move (R := 17/g 4) (T := 25/g 5)
        (ysxfa_17_move25 hp hc fwd w5))
      (ysxfa_fixes_25 hp hc)
  · have n5 : 17*g 5 ≤ 23*g 4 := le_of_not_gt w5
    by_cases w6 : 79*g 4 < 17*g 6
    · have fwd81 : 9*g 6 ≤ 81*g 1 := by linarith
      exact rn_fixes_of_step
        (parent_step_eq_of_move (R := 17/g 4) (T := 81/g 6)
          (ysxfa_17_move81 hp hc fwd n5 w6))
        (ysxfa_fixes_81 hp hc fwd81)
    · exact fixes_after_zero_moves
        (ysxfa_17_fixed hp hc fwd n5 (le_of_not_gt w6))

/-- X5 entry, A-direct, F: the cascade from 9/g1 fixes. -/
theorem ysxfa_fixes_V1 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (hc : YSXFA g) : CascadeFixes (readings g) (9/g 1/8) := by
  have hc0 := hc
  obtain ⟨x1, x2, f1, f2, f3, a1, a2, h1⟩ := hc0
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ysxfa_derived hp hc
  by_cases a6 : 79*g 1 < 9*g 6 ∧ 9*g 6 < 81*g 1
  · exact rn_fixes_of_step
      (parent_step_eq_of_move (R := 9/g 1) (T := 81/g 6)
        (ys_V1_move_81 hp hE h1 a6.1 a6.2 (fun _ _ => e1.le)))
      (ysxfa_fixes_81 hp hc a6.2.le)
  · by_cases a4 : 15*g 1 < 9*g 4 ∧ 9*g 4 < 17*g 1
    · exact rn_fixes_of_step
        (parent_step_eq_of_move (R := 9/g 1) (T := 17/g 4)
          (ys_V1_move_17 hp hE h1 a4.1 a4.2 (fun x y => (a6 ⟨x, y⟩).elim)))
        (ysxfa_fixes_17 hp hc a4.2.le)
    · exact fixes_after_zero_moves (ys_V1_fixed hp hE h1 a4 a6)

#print axioms ysxfa_derived
#print axioms ysxfa_17_core
#print axioms ysxfa_17_x5_inway
#print axioms ysxfa_17_x6_inway
#print axioms ysxfa_17_next_le
#print axioms ysxfa_17_move25
#print axioms ysxfa_17_move81
#print axioms ysxfa_17_fixed
#print axioms ysxfa_81_core
#print axioms ysxfa_81_x5_phase
#print axioms ysxfa_81_x5_clear
#print axioms ysxfa_81_move25
#print axioms ysxfa_81_fixed
#print axioms ysxfa_25_core
#print axioms ysxfa_25_x6_phase
#print axioms ysxfa_25_x6_clear
#print axioms ysxfa_25_move89
#print axioms ysxfa_25_fixed
#print axioms ysxfa_89_core
#print axioms ysxfa_89_x3_phase
#print axioms ysxfa_89_x3_clear
#print axioms ysxfa_89_move17
#print axioms ysxfa_89_fixed
#print axioms ysxfa_17g3_fixed
#print axioms ysxfa_fixes_89
#print axioms ysxfa_fixes_25
#print axioms ysxfa_fixes_81
#print axioms ysxfa_fixes_17
#print axioms ysxfa_fixes_V1

end N8Review.ClaudeRoot1YSlow1XFA
