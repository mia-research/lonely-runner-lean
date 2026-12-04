import Root2NativeSeedRouteDec4V10

/-! Exact closed Parent2 named-A route. A is an algebraic seed, not asserted
visited by the original start cascade. All event choices use accepted native
step/max results; the final point-to-cascade converter is tagged provisional. -/
namespace N8Review.Root2NativeSeedRouteDec4V11

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Root2NativeSeedRouteDec4V2 N8Review.Root2NativeSeedRouteDec4V8
open N8Review.Root2NativeSeedRouteDec4V9 N8Review.Root2NativeSeedRouteDec4V10

theorem root2_readings_positive {g : Fin 7 → ℝ} (hp : Root2Domain g) :
    ∀ d ∈ readings g, 0 < d := by
  intro d hd
  obtain ⟨i,hi⟩ := reading_index_of_mem hd
  rw [← hi]
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,_⟩
  fin_cases i
  · change 0 < g 0; rw [h0]; norm_num
  · change 0 < g 1; linarith
  · change 0 < g 2; linarith
  · change 0 < g 3; linarith
  · change 0 < g 4; linarith
  · change 0 < g 5; linarith
  · change 0 < g 6; linarith

theorem fixed_step_excludes_InWay {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (R : ℝ) (hfix : step (readings g) (R/8) = R/8)
    (i : Fin 7) (hw : InWay (g i) (R/8)) : False := by
  have hmove := isMove_step (readings g) (R/8)
  rcases hmove with ⟨hclear,_⟩ | ⟨d,hd,hway,htarget,hmax⟩
  · exact hclear (g i) (reading_mem g i) hw
  · have hpos := root2_readings_positive hp d hd
    have hlt := lt_nextOpening hpos hway
    rw [hfix] at htarget
    linarith

theorem root2_seed_time_bounds {g : Fin 7 → ℝ} (hp : Root2Domain g) :
    1 ≤ 9/g 4 ∧ 1 ≤ 33/g 6 ∧ 1 ≤ 9/g 3 ∧
    1 ≤ 49/g 6 ∧ 1 ≤ 17/g 5 ∧ 1 ≤ 57/g 6 := by
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,h6l,h6u,_⟩
  have h4pos : (0:ℝ)<g 4 := by rcases hp with ⟨_,_,_,_,_,_,_,h,_,_,_,_,_,_⟩; linarith
  have h5pos : (0:ℝ)<g 5 := by rcases hp with ⟨_,_,_,_,_,_,_,_,_,h,_,_,_,_⟩; linarith
  have h6pos : (0:ℝ)<g 6 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ h4pos).2; nlinarith
  · apply (le_div_iff₀ h6pos).2; nlinarith
  · have h3u : g 3 ≤ 5 := by rcases hp with ⟨_,_,_,_,_,_,h,_,_,_,_,_,_,_⟩; exact h
    have h3pos : (0:ℝ)<g 3 := by rcases hp with ⟨_,_,_,_,_,h,_,_,_,_,_,_,_,_⟩; linarith
    apply (le_div_iff₀ h3pos).2; nlinarith
  · apply (le_div_iff₀ h6pos).2; nlinarith
  · apply (le_div_iff₀ h5pos).2; nlinarith
  · apply (le_div_iff₀ h6pos).2; nlinarith

theorem root2_lonely_from_clear {g : Fin 7 → ℝ} (R : ℝ)
    (hclear : ∀ i : Fin 7, (1/8:ℝ) ≤ distInt (g i*(R/8))) :
    LonelyAt (readings g) (R/8) := by
  intro d hd
  obtain ⟨i,hi⟩ := reading_index_of_mem hd
  rw [← hi]
  exact hclear i

/-- A clear native point exists on every exact point of the stored closed
Parent2 domain. The theorem follows the actual local selector branches from A,
without claiming that the initial cascade visits A. -/
theorem root2_named_A_has_later_clearpoint {g : Fin 7 → ℝ}
    (hp : Root2Domain g) :
    ∃ R : ℝ, 1 ≤ R ∧ LonelyAt (readings g) (R/8) := by
  have htimes := root2_seed_time_bounds hp
  by_cases hfast : 9*g 6 < 33*g 4
  · have hfastband : 31*g 4 < 9*g 6 ∧ 9*g 6 < 33*g 4 := by
      constructor
      · rcases hp with ⟨_,_,_,_,_,_,_,_,h4u,_,_,h6l,_,_⟩; nlinarith
      · exact hfast
    have hAF := A_fast_move_and_fixed hp hfastband
    have hclear : ∀ i : Fin 7, (1/8:ℝ) ≤ distInt (g i*(33/g 6/8)) :=
      fun i => F4_clear_all hp hfastband i
    refine ⟨33/g 6, htimes.2.1, root2_lonely_from_clear (33/g 6) hclear⟩
  · have hnotfast : ¬(31*g 4 < 9*g 6 ∧ 9*g 6 < 33*g 4) := by
      intro h
      exact hfast h.2
    have htop := A_top_clear_if_not_band hp hnotfast
    by_cases hx3 : A3AtA g
    · have hAtoX : IsMove (readings g) (9/g 4/8) (9/g 3/8) :=
        A3_actual_move hp hx3 htop
      have hX := X_actual_step_cases hp hx3
      rcases hX with hXfix | ⟨hX5,hXT⟩ | ⟨hnoX5,hZ,hXY⟩
      · have hnoX5 : ¬X5AtX g := by
          intro hh
          exact fixed_step_excludes_InWay hp (9/g 3)
            (parent_step_eq_of_move hAtoX ▸ hXfix) 5 (X5_phase hp hh).1
        have hnoZ : ¬ZAtX g := by
          intro hh
          exact fixed_step_excludes_InWay hp (9/g 3)
            (parent_step_eq_of_move hAtoX ▸ hXfix) 6 (Z_phase hp hh).1
        have hclear : ∀ i : Fin 7, (1/8:ℝ) ≤ distInt (g i*(9/g 3/8)) := by
          intro i
          by_cases hi5 : i=5
          · subst i; exact X5_clear_if_not_band hp hx3 hnoX5
          · by_cases hi6 : i=6
            · subst i; exact Z_clear_if_not_band hp hx3 hnoZ
            · exact X_clear_except_5_6 hp hx3 i hi5 hi6
        exact ⟨9/g 3, htimes.1.2.2, root2_lonely_from_clear (9/g 3) hclear⟩
      · have hTcases := T_direct_actual_step_cases hp hx3 hX5
        rcases hTcases with hTfix | ⟨hW,hTF⟩
        · have hnoW : ¬WAtT g := by
            intro hh
            exact fixed_step_excludes_InWay hp (17/g 5) hTfix 6 (W_phase hp hh).1
          have hclear : ∀ i : Fin 7, (1/8:ℝ) ≤ distInt (g i*(17/g 5/8)) := by
            intro i
            by_cases hi6 : i=6
            · subst i; exact Wdirect_clear_if_not_band hp hX5 hnoW
            · exact T_direct_clear_except_6 hp hx3 hX5 i hi6
          exact ⟨17/g 5, htimes.2.2.2.2.1, root2_lonely_from_clear (17/g 5) hclear⟩
        · have hTleF : 17/g 5 ≤ 57/g 6 := by
            rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 5) (by linarith : (0:ℝ)<g 6)]
            exact le_of_lt hW.2
          have hclear := F7_clear_all hp hx3 hW hTleF
          exact ⟨57/g 6, htimes.2.2.2.2.2, root2_lonely_from_clear (57/g 6) hclear⟩
      · have hYcases := Y_actual_step_cases hp hx3 hZ
        rcases hYcases with hYfix | ⟨hY5,hYT⟩
        · have hnoY5 : ¬Y5AtY g := by
            intro hh
            exact fixed_step_excludes_InWay hp (49/g 6) hYfix 5 (Y5_phase hp hh).1
          have hclear : ∀ i : Fin 7, (1/8:ℝ) ≤ distInt (g i*(49/g 6/8)) := by
            intro i
            by_cases hi5 : i=5
            · subst i; exact Y5_clear_if_not_band hp hnoY5
            · exact Y_clear_except_5 hp hx3 hZ i hi5
          exact ⟨49/g 6, htimes.2.2.1, root2_lonely_from_clear (49/g 6) hclear⟩
        · have hTcases := T_actual_step_cases hp hx3 hY5
          rcases hTcases with hTfix | ⟨hW,hTF⟩
          · have hnoW : ¬WAtT g := by
              intro hh
              exact fixed_step_excludes_InWay hp (17/g 5) hTfix 6 (W_phase hp hh).1
            have hclear : ∀ i : Fin 7, (1/8:ℝ) ≤ distInt (g i*(17/g 5/8)) := by
              intro i
              by_cases hi6 : i=6
              · subst i; exact W_clear_if_not_band hp hY5 hnoW
              · exact T_clear_except_6 hp hx3 hY5 i hi6
            exact ⟨17/g 5, htimes.2.2.2.2.1, root2_lonely_from_clear (17/g 5) hclear⟩
          · have hTleF : 17/g 5 ≤ 57/g 6 := by
              rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 5) (by linarith : (0:ℝ)<g 6)]
              exact le_of_lt hW.2
            have hclear := F7_clear_all hp hx3 hW hTleF
            exact ⟨57/g 6, htimes.2.2.2.2.2, root2_lonely_from_clear (57/g 6) hclear⟩
    · have hclear := A_all_clear_if_no_active hp htop hx3
      exact ⟨9/g 4, htimes.1.1, root2_lonely_from_clear (9/g 4) hclear⟩

/-- [PROVISIONAL: counting tool] Reuse the already-paid lonely-point converter
on the actual positive reading set; this does not assert that A itself is on
the initial cascade. -/
theorem root2_native_cascade_fixes {g : Fin 7 → ℝ}
    (hp : Root2Domain g) : CascadeFixes (readings g) (1/8) := by
  obtain ⟨R,hR,hlonely⟩ := root2_named_A_has_later_clearpoint hp
  have hpos := root2_readings_positive hp
  have htime : (1/8:ℝ) ≤ R/8 :=
    div_le_div_of_nonneg_right hR (by norm_num : (0:ℝ)≤8)
  obtain ⟨N,hN⟩ := exists_fixed_of_lonely (ds := readings g)
    (t₀ := (1/8:ℝ)) (s := R/8) hpos (by norm_num) hlonely htime
  exact ⟨cascadeSeq (readings g) (1/8), cascadeSeq_zero _ _,
    cascadeSeq_isMove _ _, N, hN⟩

#print axioms root2_readings_positive
#print axioms fixed_step_excludes_InWay
#print axioms root2_seed_time_bounds
#print axioms root2_lonely_from_clear
#print axioms root2_named_A_has_later_clearpoint
#print axioms root2_native_cascade_fixes
end N8Review.Root2NativeSeedRouteDec4V11
