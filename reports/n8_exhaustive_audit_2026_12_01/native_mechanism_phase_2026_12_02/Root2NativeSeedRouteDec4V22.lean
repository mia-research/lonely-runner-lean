import Root2NativeSeedRouteDec4V16

/-! Root2 native route continuation. This module adds the exact A opening
partition and the X5-at-X T phase; root owns compilation. -/
namespace N8Review.Root2NativeSeedRouteDec4V22

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Root2NativeSeedRouteDec4V2 N8Review.Root2NativeSeedRouteDec4V8
open N8Review.Root2NativeSeedRouteDec4V16

def A3AtA (g : Fin 7 → ℝ) : Prop := 7*g 4 < 9*g 3

theorem A_top_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hnot : ¬(31*g 4 < 9*g 6 ∧ 9*g 6 < 33*g 4)) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 4/8)) := by
  rcases hp with ⟨_,_,_,_,_,_,_,h4l,h4u,_,_,h6l,h6u,_⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  have hlow : 31*g 4 < 9*g 6 := by nlinarith
  have hhi : 9*g 6 ≤ 39*g 4 := by nlinarith
  have h33 : 33*g 4 ≤ 9*g 6 := by
    by_contra hh
    exact hnot ⟨hlow, by linarith⟩
  apply ratio_clear hpos 4 <;> norm_num <;> linarith

theorem A3_clear_if_not_active {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hnot : ¬ A3AtA g) :
    (1/8:ℝ) ≤ distInt (g 3*(9/g 4/8)) := by
  rcases hp with ⟨_,_,_,_,_,h3l,_,h4l,_,_,_,_,_,_⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  change ¬(7*g 4 < 9*g 3) at hnot
  have hu : 9*g 3 ≤ 7*g 4 := le_of_not_gt hnot
  apply ratio_clear hpos 0 <;> norm_num <;> nlinarith

theorem A_clear_except_3 {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (htop : (1/8:ℝ) ≤ distInt (g 6*(9/g 4/8)))
    (i : Fin 7) (hi3 : i ≠ 3) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 4/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,_,_,_⟩
  have hpos : (0:ℝ)<g 4 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 4/8))
    rw [h0]
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 4/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 4/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi3 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 4/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 4/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · exact htop

theorem A3_phase {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (h3 : A3AtA g) :
    InWay (g 3) (9/g 4/8) ∧ nextOpening (g 3) (9/g 4/8) = 9/g 3/8 := by
  rcases hp with ⟨_,_,_,_,_,_,h3u,h4l,_,_,_,_,_,_⟩
  have h := ratio_phase (d := g 3) (C := 9) (q := g 4)
    (by linarith : (0:ℝ)<g 4) 1 (by norm_num; exact h3)
      (by norm_num; nlinarith)
  refine ⟨h.1, ?_⟩
  calc
    nextOpening (g 3) (9/g 4/8) = (((1:ℤ):ℝ)+1/8)/g 3 := h.2
    _ = 9/g 3/8 := by ring

theorem A3_actual_move {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (h3 : A3AtA g) (htop : (1/8:ℝ) ≤ distInt (g 6*(9/g 4/8))) :
    IsMove (readings g) (9/g 4/8) (9/g 3/8) := by
  have hphase := A3_phase hp h3
  apply parent_move_of_unique_blocker (R := 9/g 4) (T := 9/g 3) 3 hphase.1 ?_
    (by simpa using hphase.2)
  intro d hd hw
  obtain ⟨i,hi⟩ := reading_index_of_mem hd
  by_cases hidx : i=3
  · subst i; exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (A_clear_except_3 hp htop i hidx)) hw).elim

theorem A_all_clear_if_no_active {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (htop : (1/8:ℝ) ≤ distInt (g 6*(9/g 4/8)))
    (h3 : ¬A3AtA g) :
    ∀ i : Fin 7, (1/8:ℝ) ≤ distInt (g i*(9/g 4/8)) := by
  intro i
  by_cases hi3 : i=3
  · subst i
    exact A3_clear_if_not_active hp h3
  · exact A_clear_except_3 hp htop i hi3

/-- At T from the active-X5 branch, all readers but the fast label clear.
This uses the actual X5 phase inequalities, not the later-entry Y assumption. -/
theorem T_direct_clear_except_6 {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (h5 : X5AtX g)
    (i : Fin 7) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(17/g 5/8)) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 5 := by linarith
  have hx3b := x3_after_A_bounds hp0 hx3
  have h5lo : 70/9 < g 5 := by nlinarith [hx3b.1,h5.1]
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(17/g 5/8))
    rw [h0]
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 1*(17/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 2*(17/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · change (1/8:ℝ) ≤ distInt (g 3*(17/g 5/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [h5.1,h5.2,hx3b.1]
  · change (1/8:ℝ) ≤ distInt (g 4*(17/g 5/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [h5.1,hx3b.2,h4l]
  · change (1/8:ℝ) ≤ distInt (g 5*(17/g 5/8))
    apply ratio_clear hpos 2 <;> norm_num <;> nlinarith
  · exact (hi6 rfl).elim

theorem Wdirect_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (h5 : X5AtX g) (hnot : ¬ WAtT g) :
    (1/8:ℝ) ≤ distInt (g 6*(17/g 5/8)) := by
  have hp0 := hp
  have hx3b := x3_after_A_bounds hp0 hx3
  rcases hp with ⟨_,_,_,_,_,h3l,_,_,_,_,h5u,h6l,h6u,_⟩
  have hpos : (0:ℝ)<g 5 := by linarith
  have h5lo : 70/9 < g 5 := by nlinarith [hx3b.1,h5.1]
  have hlow : 49*g 5 < 17*g 6 := by nlinarith
  have hhi : 17*g 6 < 1989/35*g 5 := by nlinarith [h5lo,h6u]
  have h55 : 17*g 6 ≤ 55*g 5 := by
    by_contra h
    exact hnot ⟨by linarith, by nlinarith⟩
  apply ratio_clear hpos 6 <;> norm_num <;> nlinarith

theorem directX5_W_phase {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (h5 : X5AtX g) (hw : WAtT g) :
    InWay (g 6) (17/g 5/8) ∧ nextOpening (g 6) (17/g 5/8) = 57/g 6/8 :=
  W_phase hp hw

theorem T_direct_actual_step_cases {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (h5 : X5AtX g) :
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
        · exact ((not_lt_of_ge (T_direct_clear_except_6 hp hx3 h5 0 (by decide))) hway).elim
        · exact ((not_lt_of_ge (T_direct_clear_except_6 hp hx3 h5 1 (by decide))) hway).elim
        · exact ((not_lt_of_ge (T_direct_clear_except_6 hp hx3 h5 2 (by decide))) hway).elim
        · exact ((not_lt_of_ge (T_direct_clear_except_6 hp hx3 h5 3 (by decide))) hway).elim
        · exact ((not_lt_of_ge (T_direct_clear_except_6 hp hx3 h5 4 (by decide))) hway).elim
        · exact ((not_lt_of_ge (T_direct_clear_except_6 hp hx3 h5 5 (by decide))) hway).elim
        · change step (readings g) (17/g 5/8) = nextOpening (g 6) (17/g 5/8) at htarget
          rw [hwph.2] at htarget
          exact htarget
    exact ⟨hw,hstep⟩
  · left
    have hclear : ∀ i : Fin 7, ¬InWay (g i) (17/g 5/8) := by
      intro i
      by_cases hi6 : i=6
      · subst i
        exact not_lt_of_ge (Wdirect_clear_if_not_band hp hx3 h5 hw)
      · exact not_lt_of_ge (T_direct_clear_except_6 hp hx3 h5 i hi6)
    exact parent_step_eq_of_clear (R := 17/g 5) hclear

#print axioms A_top_clear_if_not_band
#print axioms A3_clear_if_not_active
#print axioms A_clear_except_3
#print axioms A3_phase
#print axioms A3_actual_move
#print axioms A_all_clear_if_no_active
#print axioms T_direct_clear_except_6
#print axioms Wdirect_clear_if_not_band
#print axioms directX5_W_phase
#print axioms T_direct_actual_step_cases
end N8Review.Root2NativeSeedRouteDec4V22
