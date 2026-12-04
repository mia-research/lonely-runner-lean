import Root50BSelectorDec4V6

/-! Rules: 1, 7, 8, 13, 16, 18, 20, 22.
Actual X selector on the existing parent-50 box. All times use scaled R=8t;
the named physical instant is R/8. -/
namespace N8Review.Root50XActualSelectorDec4V11

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Root50BSelectorDec4V6

def X2AtX (g : Fin 7 → ℝ) : Prop := 7*g 3 < 9*g 2 ∧ 9*g 2 < 9*g 3

#print axioms X2AtX

def X5AtX (g : Fin 7 → ℝ) : Prop := 15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3

#print axioms X5AtX

def ZAtX (g : Fin 7 → ℝ) : Prop := 47*g 3 < 9*g 6 ∧ 9*g 6 < 49*g 3

#print axioms ZAtX

theorem x3_after_A_bounds {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hA : 7*g 4 < 9*g 3) : 14/3 < g 3 ∧ g 4 < 45/7 := by
  rcases hp with ⟨_,_,_,_,_,_,h3u, h4l,_,_,_,_,_,_⟩
  constructor <;> nlinarith

#print axioms x3_after_A_bounds

theorem X_clear_except_2_5_6 {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hA : 7*g 4 < 9*g 3) (i : Fin 7)
    (hi2 : i ≠ 2) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 3/8)) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 3 := by linarith
  have h14 := (x3_after_A_bounds hp0 hA).1
  have h4upper := (x3_after_A_bounds hp0 hA).2
  have h45 : g 3 < g 4 := by linarith
  have h4ratio : 9*g 4 ≤ 15*g 3 := by nlinarith [h14,h4upper]
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 3/8))
    rw [h0]
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 3/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi2 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 3/8))
    apply ratio_clear hpos 1 <;> norm_num <;> ring_nf <;> norm_num <;> nlinarith only [hpos]
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 3/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [h4ratio]
  · exact (hi5 rfl).elim
  · exact (hi6 rfl).elim

#print axioms X_clear_except_2_5_6

theorem X2_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hnot : ¬ X2AtX g) :
    (1/8:ℝ) ≤ distInt (g 2*(9/g 3/8)) := by
  have hp0 := hp
  rcases hp with ⟨_,_,_,h2l,h2u,h3l,h3u,_,_,_,_,_,_,_⟩
  have hpos : (0:ℝ)<g 3 := by linarith
  have h23 : g 2 ≤ g 3 := by linarith
  by_cases h7 : 9*g 2 ≤ 7*g 3
  · apply ratio_clear hpos 0 <;> norm_num <;> nlinarith
  · have h7' : 7*g 3 < 9*g 2 := lt_of_not_ge h7
    by_cases hEq : 9*g 2 = 9*g 3
    · apply ratio_clear hpos 1 <;> norm_num <;> nlinarith
    · have h9 : 9*g 2 < 9*g 3 := by
        have hle : 9*g 2 ≤ 9*g 3 := by nlinarith [h23]
        exact lt_of_le_of_ne hle hEq
      exact (hnot ⟨h7',h9⟩).elim

#print axioms X2_clear_if_not_band

theorem X2_band_of_way {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hw : InWay (g 2) (9/g 3/8)) : X2AtX g := by
  by_contra hn
  exact (not_lt_of_ge (X2_clear_if_not_band hp hn)) hw

#print axioms X2_band_of_way

theorem X5_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hA : 7*g 4 < 9*g 3) (hnot : ¬ X5AtX g) :
    (1/8:ℝ) ≤ distInt (g 5*(9/g 3/8)) := by
  have hp0 := hp
  rcases hp with ⟨_,_,_,_,_,_,h3u,_,_,h5l,h5u,_,_,_⟩
  have hpos : (0:ℝ)<g 3 := by linarith
  have h14 := (x3_after_A_bounds hp0 hA).1
  have hlo : 9*g 3 ≤ 9*g 5 := by nlinarith
  have hhi : 9*g 5 < 17*g 3 := by nlinarith [h14,h5u]
  have h15 : 9*g 5 ≤ 15*g 3 := by
    by_contra hh
    exact hnot ⟨by linarith, hhi⟩
  apply ratio_clear hpos 1 <;> norm_num <;> linarith

#print axioms X5_clear_if_not_band

theorem X5_band_of_way {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hA : 7*g 4 < 9*g 3) (hw : InWay (g 5) (9/g 3/8)) : X5AtX g := by
  by_contra hn
  exact (not_lt_of_ge (X5_clear_if_not_band hp hA hn)) hw

#print axioms X5_band_of_way

theorem Z_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hA : 7*g 4 < 9*g 3) (hnot : ¬ ZAtX g) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 3/8)) := by
  have hp0 := hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,h6l,h6u,_⟩
  have hpos : (0:ℝ)<g 3 := by linarith
  have h14 := (x3_after_A_bounds hp0 hA).1
  have hhi : 9*g 6 < 55*g 3 := by nlinarith [h14,h6u]
  by_cases h47 : 9*g 6 ≤ 47*g 3
  · apply ratio_clear hpos 5 <;> norm_num <;> linarith
  · have h47' : 47*g 3 < 9*g 6 := lt_of_not_ge h47
    have h49 : 49*g 3 ≤ 9*g 6 := by
      by_contra h
      exact hnot ⟨h47', lt_of_not_ge h⟩
    apply ratio_clear hpos 6 <;> norm_num <;> linarith

#print axioms Z_clear_if_not_band

theorem Z_band_of_way {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hA : 7*g 4 < 9*g 3) (hw : InWay (g 6) (9/g 3/8)) : ZAtX g := by
  by_contra hn
  exact (not_lt_of_ge (Z_clear_if_not_band hp hA hn)) hw

#print axioms Z_band_of_way

theorem X2_phase {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (h : X2AtX g) :
    InWay (g 2) (9/g 3/8) ∧ nextOpening (g 2) (9/g 3/8) = 9/g 2/8 := by
  rcases hp with ⟨_,_,_,_,_,h3l,_,_,_,_,_,_,_,_⟩
  have hupper : 9*g 2 < 9*g 3 := h.2
  have hphase := ratio_phase (d := g 2) (C := 9) (q := g 3)
    (by linarith) 1 (by norm_num; exact h.1) (by norm_num; nlinarith only [hupper])
  refine ⟨hphase.1, ?_⟩
  calc
    nextOpening (g 2) (9/g 3/8) = (((1:ℤ):ℝ)+1/8)/g 2 := hphase.2
    _ = 9/g 2/8 := by ring

#print axioms X2_phase

theorem X5_phase {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (h : X5AtX g) :
    InWay (g 5) (9/g 3/8) ∧ nextOpening (g 5) (9/g 3/8) = 17/g 5/8 := by
  rcases hp with ⟨_,_,_,_,_,h3l,_,_,_,_,_,_,_,_⟩
  have hupper : 9*g 5 < 17*g 3 := h.2
  have hphase := ratio_phase (d := g 5) (C := 9) (q := g 3)
    (by linarith) 2 (by norm_num; exact h.1) (by norm_num; nlinarith only [hupper])
  refine ⟨hphase.1, ?_⟩
  calc
    nextOpening (g 5) (9/g 3/8) = (((2:ℤ):ℝ)+1/8)/g 5 := hphase.2
    _ = 17/g 5/8 := by ring

#print axioms X5_phase

theorem Z_phase {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (h : ZAtX g) :
    InWay (g 6) (9/g 3/8) ∧ nextOpening (g 6) (9/g 3/8) = 49/g 6/8 := by
  rcases hp with ⟨_,_,_,_,_,h3l,_,_,_,_,_,h6l,_,_⟩
  have hupper : 9*g 6 < 49*g 3 := h.2
  have hphase := ratio_phase (d := g 6) (C := 9) (q := g 3)
    (by linarith) 6 (by norm_num; exact h.1) (by norm_num; nlinarith only [hupper])
  refine ⟨hphase.1, ?_⟩
  calc
    nextOpening (g 6) (9/g 3/8) = (((6:ℤ):ℝ)+1/8)/g 6 := hphase.2
    _ = 49/g 6/8 := by ring

#print axioms Z_phase

theorem B_after_Y {g : Fin 7 → ℝ} (hp : Root50Domain g) : 49/g 6 < 9/g 2 :=
  N8Review.Root50BSelectorDec4V6.B_after_Y hp

#print axioms B_after_Y

theorem T_after_Y {g : Fin 7 → ℝ} (hp : Root50Domain g) : 49/g 6 < 17/g 5 := by
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,h5u,h6l,_,_⟩
  rw [div_lt_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 5)]
  nlinarith

#print axioms T_after_Y

/-- With the actual A→X history, simultaneous X2 and X5 activity forces
B=9/g2 to be later than T=17/g5. This excludes the apparent B/T tie and
T-selected branch from the actual selector. -/
theorem B_later_than_T_when_X2_X5 {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hA : 7*g 4 < 9*g 3) (h2 : X2AtX g) (h5 : X5AtX g) :
    17/g 5 < 9/g 2 := by
  have h3 := (x3_after_A_bounds hp hA).1
  rcases hp with ⟨_,_,_,h2l,h2u,_,_,_,_,h5l,_,_,_,_⟩
  have hnum : 17*g 2 < 9*g 5 := by nlinarith [h3,h5.1,h2u]
  rw [div_lt_div_iff₀ (by linarith : (0:ℝ)<g 5) (by linarith : (0:ℝ)<g 2)]
  nlinarith

#print axioms B_later_than_T_when_X2_X5

/-- Full actual X maximum classification. On the A→X history, if x2 is active
it wins over any active x5; if x5 wins then x2 is clear. The top reader can
win only when both are clear. -/
theorem X_actual_step_cases {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hA : 7*g 4 < 9*g 3) :
    step (readings g) (9/g 3/8) = 9/g 3/8 ∨
    (X2AtX g ∧ step (readings g) (9/g 3/8)=9/g 2/8) ∨
    (¬X2AtX g ∧ X5AtX g ∧ step (readings g) (9/g 3/8)=17/g 5/8) ∨
    (¬X2AtX g ∧ ¬X5AtX g ∧ ZAtX g ∧ step (readings g) (9/g 3/8)=49/g 6/8) ∨
    (¬X2AtX g ∧ ¬X5AtX g ∧ ¬ZAtX g ∧ step (readings g) (9/g 3/8)=9/g 3/8) := by
  have hm := isMove_step (readings g) (9/g 3/8)
  rcases hm with ⟨hclear,hfixed⟩ | ⟨d,hd,hway,htarget,hmax⟩
  · exact Or.inl hfixed
  · obtain ⟨i,hi⟩ := reading_index_of_mem hd
    rw [← hi] at hway htarget
    fin_cases i
    · exact ((not_lt_of_ge (X_clear_except_2_5_6 hp hA 0 (by decide) (by decide) (by decide))) hway).elim
    · exact ((not_lt_of_ge (X_clear_except_2_5_6 hp hA 1 (by decide) (by decide) (by decide))) hway).elim
    · have h2 := X2_band_of_way hp hway
      have h2p := X2_phase hp h2
      have hstep : step (readings g) (9/g 3/8)=9/g 2/8 := by
        change step (readings g) (9/g 3/8)=nextOpening (g 2) (9/g 3/8) at htarget
        rw [h2p.2] at htarget
        exact htarget
      exact Or.inr (Or.inl ⟨h2,hstep⟩)
    · exact ((not_lt_of_ge (X_clear_except_2_5_6 hp hA 3 (by decide) (by decide) (by decide))) hway).elim
    · exact ((not_lt_of_ge (X_clear_except_2_5_6 hp hA 4 (by decide) (by decide) (by decide))) hway).elim
    · have h5 := X5_band_of_way hp hA hway
      have h5p := X5_phase hp h5
      have hstep : step (readings g) (9/g 3/8)=17/g 5/8 := by
        change step (readings g) (9/g 3/8)=nextOpening (g 5) (9/g 3/8) at htarget
        rw [h5p.2] at htarget
        exact htarget
      have h2not : ¬ X2AtX g := by
        intro h2
        have h2p := X2_phase hp h2
        have hmax2 := hmax (g 2) (reading_mem g 2) h2p.1
        rw [h2p.2] at hmax2
        rw [hstep] at hmax2
        have hlater := B_later_than_T_when_X2_X5 hp hA h2 h5
        have hTltB8 : 17/g 5/8 < 9/g 2/8 :=
          div_lt_div_of_pos_right hlater (by norm_num)
        exact (not_lt_of_ge hmax2 hTltB8).elim
      exact Or.inr (Or.inr (Or.inl ⟨h2not,h5,hstep⟩))
    · have hz := Z_band_of_way hp hA hway
      have hzp := Z_phase hp hz
      have hstep : step (readings g) (9/g 3/8)=49/g 6/8 := by
        change step (readings g) (9/g 3/8)=nextOpening (g 6) (9/g 3/8) at htarget
        rw [hzp.2] at htarget
        exact htarget
      have h2not : ¬ X2AtX g := by
        intro h2
        have h2p := X2_phase hp h2
        have hmax2 := hmax (g 2) (reading_mem g 2) h2p.1
        rw [h2p.2] at hmax2
        rw [hstep] at hmax2
        have hYltB := B_after_Y hp
        have hYltB8 : 49/g 6/8 < 9/g 2/8 := div_lt_div_of_pos_right hYltB (by norm_num)
        exact (not_lt_of_ge hmax2 hYltB8).elim
      have h5not : ¬ X5AtX g := by
        intro h5
        have h5p := X5_phase hp h5
        have hmax5 := hmax (g 5) (reading_mem g 5) h5p.1
        rw [h5p.2] at hmax5
        rw [hstep] at hmax5
        have hYltT := T_after_Y hp
        have hYltT8 : 49/g 6/8 < 17/g 5/8 := div_lt_div_of_pos_right hYltT (by norm_num)
        exact (not_lt_of_ge hmax5 hYltT8).elim
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2not,h5not,hz,hstep⟩)))

#print axioms X_actual_step_cases

end N8Review.Root50XActualSelectorDec4V11
