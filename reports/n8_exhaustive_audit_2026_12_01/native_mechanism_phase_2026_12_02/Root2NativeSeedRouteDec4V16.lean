import Root2NativeSeedRouteDec4V8

/-! Continuation of the exact Root2 A-seed tree: the Z-only X branch reaches
Y=49/g6, where x5 may be newly active even if it was clear at X. This file
proves the Y/T/F7 local actual-step cases. Root owns compilation. -/
namespace N8Review.Root2NativeSeedRouteDec4V16

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Root2NativeSeedRouteDec4V2 N8Review.Root2NativeSeedRouteDec4V8

def Y5AtY (g : Fin 7 → ℝ) : Prop :=
  15*g 6 < 49*g 5 ∧ 49*g 5 < 17*g 6

def WAtT (g : Fin 7 → ℝ) : Prop :=
  55*g 5 < 17*g 6 ∧ 17*g 6 < 57*g 5

theorem Y_clear_except_5 {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (hz : ZAtX g)
    (i : Fin 7) (hi5 : i ≠ 5) :
    (1/8:ℝ) ≤ distInt (g i*(49/g 6/8)) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  have hx3b := x3_after_A_bounds hp0 hx3
  have hy3lo : 9*g 6 < 49*g 3 := hz.2
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(49/g 6/8))
    rw [h0]
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 1*(49/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 2*(49/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 3*(49/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [hy3lo,h3u,h6l]
  · change (1/8:ℝ) ≤ distInt (g 4*(49/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [hx3b.2,h4l,h6l]
  · exact (hi5 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 6*(49/g 6/8))
    apply ratio_clear hpos 6 <;> norm_num <;> nlinarith

theorem Y5_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hnot : ¬ Y5AtY g) :
    (1/8:ℝ) ≤ distInt (g 5*(49/g 6/8)) := by
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,h5l,h5u,h6l,h6u,_⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  have hhi : 49*g 5 < 17*g 6 := by nlinarith
  have hlow : 49*g 5 ≤ 15*g 6 := by
    by_contra h
    exact hnot ⟨by linarith, hhi⟩
  apply ratio_clear hpos 1 <;> norm_num <;> linarith

theorem Y5_band_of_way {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hw : InWay (g 5) (49/g 6/8)) : Y5AtY g := by
  by_contra hnot
  exact (not_lt_of_ge (Y5_clear_if_not_band hp hnot)) hw

theorem Y5_phase {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hy : Y5AtY g) :
    InWay (g 5) (49/g 6/8) ∧ nextOpening (g 5) (49/g 6/8) = 17/g 5/8 := by
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,h5l,_,h6l,_,_⟩
  have h := ratio_phase (d := g 5) (C := 49) (q := g 6)
    (by linarith : (0:ℝ)<g 6) 2 (by norm_num; exact hy.1) (by norm_num; exact hy.2)
  refine ⟨h.1, ?_⟩
  calc
    nextOpening (g 5) (49/g 6/8) = (((2:ℤ):ℝ)+1/8)/g 5 := h.2
    _ = 17/g 5/8 := by ring

theorem Y_actual_step_cases {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (hz : ZAtX g) :
    step (readings g) (49/g 6/8) = 49/g 6/8 ∨
    (Y5AtY g ∧ step (readings g) (49/g 6/8) = 17/g 5/8) := by
  by_cases hy : Y5AtY g
  · right
    have hyph := Y5_phase hp hy
    have hmove := isMove_step (readings g) (49/g 6/8)
    have hstep : step (readings g) (49/g 6/8) = 17/g 5/8 := by
      rcases hmove with ⟨hclear,_⟩ | ⟨d,hd,hway,htarget,hmax⟩
      · exact (hclear (g 5) (reading_mem g 5) hyph.1).elim
      · obtain ⟨i,hi⟩ := reading_index_of_mem hd
        rw [← hi] at hway htarget
        fin_cases i
        · exact ((not_lt_of_ge (Y_clear_except_5 hp hx3 hz 0 (by decide))) hway).elim
        · exact ((not_lt_of_ge (Y_clear_except_5 hp hx3 hz 1 (by decide))) hway).elim
        · exact ((not_lt_of_ge (Y_clear_except_5 hp hx3 hz 2 (by decide))) hway).elim
        · exact ((not_lt_of_ge (Y_clear_except_5 hp hx3 hz 3 (by decide))) hway).elim
        · exact ((not_lt_of_ge (Y_clear_except_5 hp hx3 hz 4 (by decide))) hway).elim
        · change step (readings g) (49/g 6/8) = nextOpening (g 5) (49/g 6/8) at htarget
          rw [hyph.2] at htarget
          exact htarget
        · exact ((not_lt_of_ge (Y_clear_except_5 hp hx3 hz 6 (by decide))) hway).elim
    exact ⟨hy,hstep⟩
  · left
    have hclear : ∀ i : Fin 7, ¬InWay (g i) (49/g 6/8) := by
      intro i
      by_cases hi5 : i=5
      · subst i
        exact not_lt_of_ge (Y5_clear_if_not_band hp hy)
      · exact not_lt_of_ge (Y_clear_except_5 hp hx3 hz i hi5)
    exact parent_step_eq_of_clear (R := 49/g 6) hclear

theorem T_clear_except_6 {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (hy : Y5AtY g)
    (i : Fin 7) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(17/g 5/8)) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 5 := by linarith
  have hx3b := x3_after_A_bounds hp0 hx3
  have h5strict : 375/49 < g 5 := by nlinarith [hy.1,h6l]
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(17/g 5/8))
    rw [h0]
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 1*(17/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 2*(17/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 3*(17/g 5/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [hx3b.1,h5u]
  · change (1/8:ℝ) ≤ distInt (g 4*(17/g 5/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [hx3b.2,h4l,h5strict]
  · change (1/8:ℝ) ≤ distInt (g 5*(17/g 5/8))
    apply ratio_clear hpos 2 <;> norm_num <;> nlinarith
  · exact (hi6 rfl).elim

theorem W_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hy : Y5AtY g) (hnot : ¬ WAtT g) :
    (1/8:ℝ) ≤ distInt (g 6*(17/g 5/8)) := by
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,h5u,h6l,h6u,_⟩
  have hpos : (0:ℝ)<g 5 := by linarith
  have hlow : 49*g 5 < 17*g 6 := hy.2
  have hhi : 17*g 6 < 833/15*g 5 := by nlinarith [hy.1]
  have h55 : 17*g 6 ≤ 55*g 5 := by
    by_contra h
    exact hnot ⟨by linarith, by nlinarith⟩
  apply ratio_clear hpos 6 <;> norm_num <;> nlinarith

theorem W_band_of_way {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hy : Y5AtY g) (hw : InWay (g 6) (17/g 5/8)) : WAtT g := by
  by_contra hnot
  exact (not_lt_of_ge (W_clear_if_not_band hp hy hnot)) hw

theorem W_phase {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hw : WAtT g) :
    InWay (g 6) (17/g 5/8) ∧ nextOpening (g 6) (17/g 5/8) = 57/g 6/8 := by
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,h6l,_,_⟩
  have h := ratio_phase (d := g 6) (C := 17) (q := g 5)
    (by linarith : (0:ℝ)<g 5) 7 (by norm_num; exact hw.1) (by norm_num; exact hw.2)
  refine ⟨h.1, ?_⟩
  calc
    nextOpening (g 6) (17/g 5/8) = (((7:ℤ):ℝ)+1/8)/g 6 := h.2
    _ = 57/g 6/8 := by ring

theorem T_actual_step_cases {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (hy : Y5AtY g) :
    step (readings g) (17/g 5/8) = 17/g 5/8 ∨
    (WAtT g ∧ step (readings g) (17/g 5/8) = 57/g 6/8) := by
  by_cases hw : WAtT g
  · right
    have hwph := W_phase hp hw
    have hmove := isMove_step (readings g) (17/g 5/8)
    have hstep : step (readings g) (17/g 5/8) = 57/g 6/8 := by
      rcases hmove with ⟨hclear,_⟩ | ⟨d,hd,hway,htarget,hmax⟩
      · exact (hclear (g 6) (reading_mem g 6) hwph.1).elim
      · obtain ⟨i,hi⟩ := reading_index_of_mem hd
        rw [← hi] at hway htarget
        fin_cases i
        · exact ((not_lt_of_ge (T_clear_except_6 hp hx3 hy 0 (by decide))) hway).elim
        · exact ((not_lt_of_ge (T_clear_except_6 hp hx3 hy 1 (by decide))) hway).elim
        · exact ((not_lt_of_ge (T_clear_except_6 hp hx3 hy 2 (by decide))) hway).elim
        · exact ((not_lt_of_ge (T_clear_except_6 hp hx3 hy 3 (by decide))) hway).elim
        · exact ((not_lt_of_ge (T_clear_except_6 hp hx3 hy 4 (by decide))) hway).elim
        · exact ((not_lt_of_ge (T_clear_except_6 hp hx3 hy 5 (by decide))) hway).elim
        · change step (readings g) (17/g 5/8) = nextOpening (g 6) (17/g 5/8) at htarget
          rw [hwph.2] at htarget
          exact htarget
    exact ⟨hw,hstep⟩
  · left
    have hclear : ∀ i : Fin 7, ¬InWay (g i) (17/g 5/8) := by
      intro i
      by_cases hi6 : i=6
      · subst i
        exact not_lt_of_ge (W_clear_if_not_band hp hy hw)
      · exact not_lt_of_ge (T_clear_except_6 hp hx3 hy i hi6)
    exact parent_step_eq_of_clear (R := 17/g 5) hclear

theorem F7_clear_all {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (hw : WAtT g)
    (hTleF : 17/g 5 ≤ 57/g 6) :
    ∀ i : Fin 7, (1/8:ℝ) ≤ distInt (g i*(57/g 6/8)) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  have hx3b := x3_after_A_bounds hp0 hx3
  intro i
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(57/g 6/8))
    rw [h0]
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 1*(57/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 2*(57/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 3*(57/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [hx3b.1,h3u,h6l]
  · change (1/8:ℝ) ≤ distInt (g 4*(57/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [hx3b.2,h4l,h6l]
  · change (1/8:ℝ) ≤ distInt (g 5*(57/g 6/8))
    apply ratio_clear hpos 2 <;> norm_num <;> nlinarith [hw.1,hw.2,hTleF,h5u,h6l]
  · change (1/8:ℝ) ≤ distInt (g 6*(57/g 6/8))
    apply ratio_clear hpos 7 <;> norm_num <;> nlinarith

#print axioms Y_clear_except_5
#print axioms Y5_clear_if_not_band
#print axioms Y5_band_of_way
#print axioms Y5_phase
#print axioms Y_actual_step_cases
#print axioms T_clear_except_6
#print axioms W_clear_if_not_band
#print axioms W_band_of_way
#print axioms W_phase
#print axioms T_actual_step_cases
#print axioms F7_clear_all
end N8Review.Root2NativeSeedRouteDec4V16
