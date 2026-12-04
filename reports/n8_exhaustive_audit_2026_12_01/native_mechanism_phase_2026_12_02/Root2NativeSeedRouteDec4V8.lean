import Root2NativeSeedRouteDec4V2

/-! Rules: 1, 7, 8, 13, 16, 18, 20, 22.
Continuation of the Root2 named A-seed analysis. Exact X phases and actual
maximum selection are derived on the same saved closed parent. Root owns
compilation; this is not yet the whole-parent consumer. -/
namespace N8Review.Root2NativeSeedRouteDec4V8

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Root2NativeSeedRouteDec4V2

def X5AtX (g : Fin 7 → ℝ) : Prop :=
  15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3

def ZAtX (g : Fin 7 → ℝ) : Prop :=
  47*g 3 < 9*g 6 ∧ 9*g 6 < 49*g 3

theorem x3_after_A_bounds {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) : 14/3 < g 3 ∧ g 4 < 45/7 := by
  rcases hp with ⟨_,_,_,_,_,_,h3u,h4l,_,_,_,_,_,_⟩
  constructor <;> nlinarith

theorem X_clear_except_5_6 {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (i : Fin 7) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(9/g 3/8)) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0:ℝ)<g 3 := by linarith
  have h14 := (x3_after_A_bounds hp0 hx3).1
  have h34 : g 3 < g 4 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 3/8))
    rw [h0]
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 3/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 3/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 3/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 3/8))
    apply ratio_clear hpos 1 <;> norm_num <;> nlinarith [hx3,h34]
  · exact (hi5 rfl).elim
  · exact (hi6 rfl).elim

theorem X5_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (hnot : ¬ X5AtX g) :
    (1/8:ℝ) ≤ distInt (g 5*(9/g 3/8)) := by
  have hp0 := hp
  rcases hp with ⟨_,_,_,_,_,_,h3u,_,_,_,h5u,_,_,_⟩
  have hpos : (0:ℝ)<g 3 := by linarith
  have h14 := (x3_after_A_bounds hp0 hx3).1
  have hlow : 9*g 3 ≤ 9*g 5 := by nlinarith
  have hhi : 9*g 5 < 17*g 3 := by nlinarith [h14,h5u]
  have h15 : 9*g 5 ≤ 15*g 3 := by
    by_contra hh
    exact hnot ⟨by linarith, hhi⟩
  apply ratio_clear hpos 1 <;> norm_num <;> linarith

theorem X5_band_of_way {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (hw : InWay (g 5) (9/g 3/8)) : X5AtX g := by
  by_contra hnot
  exact (not_lt_of_ge (X5_clear_if_not_band hp hx3 hnot)) hw

theorem Z_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (hnot : ¬ ZAtX g) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 3/8)) := by
  have hp0 := hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,h6l,h6u,_⟩
  have hpos : (0:ℝ)<g 3 := by
    rcases hp0 with ⟨_,_,_,_,_,h3l,_,_,_,_,_,_,_,_⟩; linarith
  have h14 := (x3_after_A_bounds hp0 hx3).1
  have hhi : 9*g 6 ≤ 55*g 3 := by nlinarith [h14,h6u]
  by_cases h47 : 9*g 6 ≤ 47*g 3
  · apply ratio_clear hpos 5 <;> norm_num <;> linarith
  · have h47' : 47*g 3 < 9*g 6 := lt_of_not_ge h47
    have h49 : 49*g 3 ≤ 9*g 6 := by
      by_contra h
      exact hnot ⟨h47', lt_of_not_ge h⟩
    apply ratio_clear hpos 6 <;> norm_num <;> linarith

theorem Z_band_of_way {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) (hw : InWay (g 6) (9/g 3/8)) : ZAtX g := by
  by_contra hnot
  exact (not_lt_of_ge (Z_clear_if_not_band hp hx3 hnot)) hw

theorem X5_phase {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (h5 : X5AtX g) :
    InWay (g 5) (9/g 3/8) ∧ nextOpening (g 5) (9/g 3/8) = 17/g 5/8 := by
  rcases hp with ⟨_,_,_,_,_,h3l,_,_,_,h5l,_,_,_,_⟩
  have h := ratio_phase (d := g 5) (C := 9) (q := g 3)
    (by linarith : (0:ℝ)<g 3) 2 (by norm_num; exact h5.1) (by norm_num; exact h5.2)
  refine ⟨h.1, ?_⟩
  calc
    nextOpening (g 5) (9/g 3/8) = (((2:ℤ):ℝ)+1/8)/g 5 := h.2
    _ = 17/g 5/8 := by ring

 theorem Z_phase {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hz : ZAtX g) :
    InWay (g 6) (9/g 3/8) ∧ nextOpening (g 6) (9/g 3/8) = 49/g 6/8 := by
  rcases hp with ⟨_,_,_,_,_,h3l,_,_,_,_,_,h6l,_,_⟩
  have h := ratio_phase (d := g 6) (C := 9) (q := g 3)
    (by linarith : (0:ℝ)<g 3) 6 (by norm_num; exact hz.1) (by norm_num; exact hz.2)
  refine ⟨h.1, ?_⟩
  calc
    nextOpening (g 6) (9/g 3/8) = (((6:ℤ):ℝ)+1/8)/g 6 := h.2
    _ = 49/g 6/8 := by ring

theorem X5_later_than_Z {g : Fin 7 → ℝ} (hp : Root2Domain g) :
    49/g 6 < 17/g 5 := by
  rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,h5u,h6l,_,_⟩
  rw [div_lt_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 5)]
  nlinarith

/-- Exact X selector. The generic `IsMove` maximum is retained; parent-2 box
bounds additionally rule out a tie between the two candidate openings. -/
theorem X_actual_step_cases {g : Fin 7 → ℝ} (hp : Root2Domain g)
    (hx3 : 7*g 4 < 9*g 3) :
    step (readings g) (9/g 3/8) = 9/g 3/8 ∨
    (X5AtX g ∧ step (readings g) (9/g 3/8) = 17/g 5/8) ∨
    (¬X5AtX g ∧ ZAtX g ∧ step (readings g) (9/g 3/8) = 49/g 6/8) := by
  by_cases h5 : X5AtX g
  · right; left
    have h5p := X5_phase hp h5
    have hfastLater := X5_later_than_Z hp
    have hmove := isMove_step (readings g) (9/g 3/8)
    have hstep : step (readings g) (9/g 3/8) = 17/g 5/8 := by
      rcases hmove with ⟨hclear,_⟩ | ⟨d,hd,hway,htarget,hmax⟩
      · exact (hclear (g 5) (reading_mem g 5) h5p.1).elim
      · obtain ⟨i,hi⟩ := reading_index_of_mem hd
        rw [← hi] at hway htarget
        fin_cases i
        · exact ((not_lt_of_ge (X_clear_except_5_6 hp hx3 0 (by decide) (by decide))) hway).elim
        · exact ((not_lt_of_ge (X_clear_except_5_6 hp hx3 1 (by decide) (by decide))) hway).elim
        · exact ((not_lt_of_ge (X_clear_except_5_6 hp hx3 2 (by decide) (by decide))) hway).elim
        · exact ((not_lt_of_ge (X_clear_except_5_6 hp hx3 3 (by decide) (by decide))) hway).elim
        · exact ((not_lt_of_ge (X_clear_except_5_6 hp hx3 4 (by decide) (by decide))) hway).elim
        · change step (readings g) (9/g 3/8) = nextOpening (g 5) (9/g 3/8) at htarget
          rw [h5p.2] at htarget
          exact htarget
        · change step (readings g) (9/g 3/8) = nextOpening (g 6) (9/g 3/8) at htarget
          have hz := Z_band_of_way hp hx3 hway
          have hzp := Z_phase hp hz
          have hmaxT := hmax (g 5) (reading_mem g 5) h5p.1
          rw [h5p.2] at hmaxT
          rw [hzp.2] at htarget
          rw [htarget] at hmaxT
          have hfastLater8 : 49/g 6/8 < 17/g 5/8 :=
            div_lt_div_of_pos_right hfastLater (by norm_num : (0:ℝ)<8)
          exact (not_lt_of_ge hmaxT hfastLater8).elim
    exact ⟨h5,hstep⟩
  · by_cases hz : ZAtX g
    · right; right
      have hzp := Z_phase hp hz
      have hmove := isMove_step (readings g) (9/g 3/8)
      have hstep : step (readings g) (9/g 3/8) = 49/g 6/8 := by
        rcases hmove with ⟨hclear,_⟩ | ⟨d,hd,hway,htarget,hmax⟩
        · exact (hclear (g 6) (reading_mem g 6) hzp.1).elim
        · obtain ⟨i,hi⟩ := reading_index_of_mem hd
          rw [← hi] at hway htarget
          fin_cases i
          · exact ((not_lt_of_ge (X_clear_except_5_6 hp hx3 0 (by decide) (by decide))) hway).elim
          · exact ((not_lt_of_ge (X_clear_except_5_6 hp hx3 1 (by decide) (by decide))) hway).elim
          · exact ((not_lt_of_ge (X_clear_except_5_6 hp hx3 2 (by decide) (by decide))) hway).elim
          · exact ((not_lt_of_ge (X_clear_except_5_6 hp hx3 3 (by decide) (by decide))) hway).elim
          · exact ((not_lt_of_ge (X_clear_except_5_6 hp hx3 4 (by decide) (by decide))) hway).elim
          · have h5' := X5_band_of_way hp hx3 hway
            exact (h5 h5').elim
          · change step (readings g) (9/g 3/8) = nextOpening (g 6) (9/g 3/8) at htarget
            rw [hzp.2] at htarget
            exact htarget
      exact ⟨h5,hz,hstep⟩
    · left
      have hclear : ∀ i : Fin 7, ¬InWay (g i) (9/g 3/8) := by
        intro i
        by_cases hi5 : i=5
        · subst i
          exact not_lt_of_ge (X5_clear_if_not_band hp hx3 h5)
        · by_cases hi6 : i=6
          · subst i
            exact not_lt_of_ge (Z_clear_if_not_band hp hx3 hz)
          · exact not_lt_of_ge (X_clear_except_5_6 hp hx3 i hi5 hi6)
      exact parent_step_eq_of_clear (R := 9/g 3) hclear

#print axioms x3_after_A_bounds
#print axioms X_clear_except_5_6
#print axioms X5_clear_if_not_band
#print axioms X5_band_of_way
#print axioms Z_clear_if_not_band
#print axioms Z_band_of_way
#print axioms X5_phase
#print axioms Z_phase
#print axioms X5_later_than_Z
#print axioms X_actual_step_cases
end N8Review.Root2NativeSeedRouteDec4V8
