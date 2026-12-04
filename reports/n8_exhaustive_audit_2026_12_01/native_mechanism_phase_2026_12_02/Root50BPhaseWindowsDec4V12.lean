import Root50BSelectorDec4V6

/-! Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.
Exact phase windows and actual maximum-setter opening at B=9/g2 for the
existing parent-50 domain. Times remain in scaled R=8t coordinates;
the physical time is explicitly t=R/8. -/
namespace N8Review.Root50BPhaseWindowsDec4V12

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Root50BSelectorDec4V6

def B1 (g : Fin 7 → ℝ) : Prop := 7*g 2 < 9*g 1 ∧ 9*g 1 < 9*g 2

#print axioms B1

def B4 (g : Fin 7 → ℝ) : Prop := 15*g 2 < 9*g 4 ∧ 9*g 4 < 17*g 2

#print axioms B4

def B5a (g : Fin 7 → ℝ) : Prop := 15*g 2 < 9*g 5 ∧ 9*g 5 < 17*g 2

#print axioms B5a

def B5b (g : Fin 7 → ℝ) : Prop := 23*g 2 < 9*g 5 ∧ 9*g 5 < 25*g 2

#print axioms B5b

def B6a (g : Fin 7 → ℝ) : Prop := 55*g 2 < 9*g 6 ∧ 9*g 6 < 57*g 2

#print axioms B6a

def B6b (g : Fin 7 → ℝ) : Prop := 63*g 2 < 9*g 6 ∧ 9*g 6 < 65*g 2

#print axioms B6b

def B6c (g : Fin 7 → ℝ) : Prop := 71*g 2 < 9*g 6 ∧ 9*g 6 < 73*g 2

#print axioms B6c

theorem B1_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hnot : ¬ B1 g) : (1/8:ℝ) ≤ distInt (g 1*(9/g 2/8)) := by
  rcases hp with ⟨_,h1l,_,h2l,h2u,_,_,_,_,_,_,_,_,h12⟩
  have hpos : (0:ℝ)<g 2 := by linarith
  have hlow : g 2 ≤ 9*g 1 := by nlinarith
  have htop : 9*g 1 ≤ 9*g 2 := by nlinarith [h12]
  by_cases h7 : 9*g 1 ≤ 7*g 2
  · apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · have h7' : 7*g 2 < 9*g 1 := lt_of_not_ge h7
    by_cases heq : 9*g 1 = 9*g 2
    · apply ratio_clear hpos 1 <;> norm_num <;> nlinarith
    · have h9 : 9*g 1 < 9*g 2 := lt_of_le_of_ne htop heq
      exact (hnot ⟨h7',h9⟩).elim

#print axioms B1_clear_if_not_band

theorem B1_band_of_way {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hw : InWay (g 1) (9/g 2/8)) : B1 g := by
  by_contra hn
  exact (not_lt_of_ge (B1_clear_if_not_band hp hn)) hw

#print axioms B1_band_of_way

theorem B4_clear_if_not_band {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hnot : ¬ B4 g) : (1/8:ℝ) ≤ distInt (g 4*(9/g 2/8)) := by
  rcases hp with ⟨_,_,_,_,h2u,_,_,h4l,h4u,_,_,_,_,_⟩
  have hpos : (0:ℝ)<g 2 := by linarith
  have hlow : 9*g 2 ≤ 9*g 4 := by nlinarith
  have hhigh : 9*g 4 ≤ 23*g 2 := by nlinarith
  by_cases h15 : 9*g 4 ≤ 15*g 2
  · apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · have h15' : 15*g 2 < 9*g 4 := lt_of_not_ge h15
    have h17 : 17*g 2 ≤ 9*g 4 := by
      by_contra hh
      exact hnot ⟨h15',lt_of_not_ge hh⟩
    apply ratio_clear hpos 2 <;> norm_num <;> linarith

#print axioms B4_clear_if_not_band

theorem B4_band_of_way {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hw : InWay (g 4) (9/g 2/8)) : B4 g := by
  by_contra hn
  exact (not_lt_of_ge (B4_clear_if_not_band hp hn)) hw

#print axioms B4_band_of_way

theorem B5_clear_if_not_bands {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hnot : ¬ B5a g ∧ ¬ B5b g) :
    (1/8:ℝ) ≤ distInt (g 5*(9/g 2/8)) := by
  rcases hp with ⟨_,_,_,h2l,h2u,_,_,_,_,h5l,h5u,_,_,_⟩
  have hpos : (0:ℝ)<g 2 := by linarith
  have hlow : 15*g 2 < 9*g 5 := by nlinarith
  have hhigh : 9*g 5 ≤ 24*g 2 := by nlinarith
  by_cases h17 : 17*g 2 ≤ 9*g 5
  · by_cases h23 : 9*g 5 ≤ 23*g 2
    · apply ratio_clear hpos 2 <;> norm_num <;> linarith
    · have h23' : 23*g 2 < 9*g 5 := lt_of_not_ge h23
      have h25 : 9*g 5 < 25*g 2 := by linarith [hhigh]
      exact (hnot.2 ⟨h23',h25⟩).elim
  · have hlt17 : 9*g 5 < 17*g 2 := lt_of_not_ge h17
    exact (hnot.1 ⟨hlow,hlt17⟩).elim

#print axioms B5_clear_if_not_bands

theorem B5_band_of_way {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hw : InWay (g 5) (9/g 2/8)) : B5a g ∨ B5b g := by
  by_cases ha : B5a g
  · exact Or.inl ha
  · by_cases hb : B5b g
    · exact Or.inr hb
    · have hclear := B5_clear_if_not_bands hp ⟨ha,hb⟩
      exact (not_lt_of_ge hclear hw).elim

#print axioms B5_band_of_way

theorem B6_clear_if_not_bands {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hnot : ¬ B6a g ∧ ¬ B6b g ∧ ¬ B6c g) :
    (1/8:ℝ) ≤ distInt (g 6*(9/g 2/8)) := by
  rcases hp with ⟨_,_,_,h2l,h2u,_,_,_,_,_,_,h6l,h6u,_⟩
  have hpos : (0:ℝ)<g 2 := by linarith
  have hlow : 55*g 2 < 9*g 6 := by nlinarith
  have hhigh : 9*g 6 < 79*g 2 := by nlinarith
  by_cases h63 : 9*g 6 ≤ 63*g 2
  · have h57 : 57*g 2 ≤ 9*g 6 := by
      by_contra h
      exact (hnot.1 ⟨by linarith [hlow], by linarith⟩).elim
    apply ratio_clear hpos 7 <;> norm_num <;> linarith
  · have h63' : 63*g 2 < 9*g 6 := lt_of_not_ge h63
    by_cases h71 : 9*g 6 ≤ 71*g 2
    · have h65 : 65*g 2 ≤ 9*g 6 := by
        by_contra h
        exact (hnot.2.1 ⟨by linarith [h63'], by linarith⟩).elim
      apply ratio_clear hpos 8 <;> norm_num <;> linarith
    · have h71' : 71*g 2 < 9*g 6 := lt_of_not_ge h71
      have h73 : 73*g 2 ≤ 9*g 6 := by
        by_contra h
        exact (hnot.2.2 ⟨h71', by linarith [hhigh]⟩).elim
      apply ratio_clear hpos 9 <;> norm_num <;> linarith

#print axioms B6_clear_if_not_bands

theorem B6_band_of_way {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (hw : InWay (g 6) (9/g 2/8)) : B6a g ∨ B6b g ∨ B6c g := by
  by_cases ha : B6a g
  · exact Or.inl ha
  · by_cases hb : B6b g
    · exact Or.inr (Or.inl hb)
    · by_cases hc : B6c g
      · exact Or.inr (Or.inr hc)
      · have hclear := B6_clear_if_not_bands hp ⟨ha,hb,hc⟩
        exact (not_lt_of_ge hclear hw).elim

#print axioms B6_band_of_way

theorem B_phase_of_active {g : Fin 7 → ℝ} (hp : Root50Domain g)
    (i : Fin 7) (hw : InWay (g i) (9/g 2/8)) :
    (i=1 ∧ B1 g ∧ nextOpening (g 1) (9/g 2/8)=9/g 1/8) ∨
    (i=4 ∧ B4 g ∧ nextOpening (g 4) (9/g 2/8)=17/g 4/8) ∨
    (i=5 ∧ B5a g ∧ nextOpening (g 5) (9/g 2/8)=17/g 5/8) ∨
    (i=5 ∧ B5b g ∧ nextOpening (g 5) (9/g 2/8)=25/g 5/8) ∨
    (i=6 ∧ B6a g ∧ nextOpening (g 6) (9/g 2/8)=57/g 6/8) ∨
    (i=6 ∧ B6b g ∧ nextOpening (g 6) (9/g 2/8)=65/g 6/8) ∨
    (i=6 ∧ B6c g ∧ nextOpening (g 6) (9/g 2/8)=73/g 6/8) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h2pos : (0:ℝ)<g 2 := by linarith
  fin_cases i
  · have hw0 : InWay (g 0) (9/g 2/8) := hw
    rw [h0] at hw0
    exact ((not_lt_of_ge (by
      apply ratio_clear h2pos 0 <;> norm_num <;> linarith)) hw0).elim
  · have hband := B1_band_of_way hp0 hw
    have hupper : 9*g 1 < 9*g 2 := hband.2
    have h12lt : g 1 < g 2 := by nlinarith only [hupper]
    have hph := ratio_phase (d := g 1) (C := 9) (q := g 2) h2pos 1
      (by push_cast; nlinarith only [hband.1]) (by push_cast; nlinarith only [h12lt])
    left
    refine ⟨rfl,hband, ?_⟩
    calc
      nextOpening (g 1) (9/g 2/8) = (((1:ℤ):ℝ)+1/8)/g 1 := hph.2
      _ = 9/g 1/8 := by ring
  · exact ((not_lt_of_ge (B_clear_0_2_3 hp0 2 (by decide) (by decide) (by decide) (by decide))) hw).elim
  · exact ((not_lt_of_ge (B_clear_0_2_3 hp0 3 (by decide) (by decide) (by decide) (by decide))) hw).elim
  · have hband := B4_band_of_way hp0 hw
    have hph := ratio_phase (d := g 4) (C := 9) (q := g 2) h2pos 2
      (by push_cast; nlinarith only [hband.1]) (by push_cast; nlinarith only [hband.2])
    exact Or.inr (Or.inl ⟨rfl,hband, by
      calc
        nextOpening (g 4) (9/g 2/8) = (((2:ℤ):ℝ)+1/8)/g 4 := hph.2
        _ = 17/g 4/8 := by ring⟩)
  · rcases B5_band_of_way hp0 hw with ha | hb
    · have hph := ratio_phase (d := g 5) (C := 9) (q := g 2) h2pos 2
        (by push_cast; nlinarith only [ha.1]) (by push_cast; nlinarith only [ha.2])
      exact Or.inr (Or.inr (Or.inl ⟨rfl,ha, by
        calc
          nextOpening (g 5) (9/g 2/8) = (((2:ℤ):ℝ)+1/8)/g 5 := hph.2
          _ = 17/g 5/8 := by ring⟩))
    · have hph := ratio_phase (d := g 5) (C := 9) (q := g 2) h2pos 3
        (by push_cast; nlinarith only [hb.1]) (by push_cast; nlinarith only [hb.2])
      have hopen : nextOpening (g 5) (9/g 2/8) = 25/g 5/8 := by
        calc
          nextOpening (g 5) (9/g 2/8) = (((3:ℤ):ℝ)+1/8)/g 5 := hph.2
          _ = 25/g 5/8 := by ring
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hb,hopen⟩)))
  · rcases B6_band_of_way hp0 hw with ha | hb | hc
    · have hph := ratio_phase (d := g 6) (C := 9) (q := g 2) h2pos 7
        (by push_cast; nlinarith only [ha.1]) (by push_cast; nlinarith only [ha.2])
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,ha, by
        calc
          nextOpening (g 6) (9/g 2/8) = (((7:ℤ):ℝ)+1/8)/g 6 := hph.2
          _ = 57/g 6/8 := by ring⟩))))
    · have hph := ratio_phase (d := g 6) (C := 9) (q := g 2) h2pos 8
        (by push_cast; nlinarith only [hb.1]) (by push_cast; nlinarith only [hb.2])
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hb, by
        calc
          nextOpening (g 6) (9/g 2/8) = (((8:ℤ):ℝ)+1/8)/g 6 := hph.2
          _ = 65/g 6/8 := by ring⟩)))))
    · have hph := ratio_phase (d := g 6) (C := 9) (q := g 2) h2pos 9
        (by push_cast; nlinarith only [hc.1]) (by push_cast; nlinarith only [hc.2])
      have hopen : nextOpening (g 6) (9/g 2/8) = 73/g 6/8 := by
        calc
          nextOpening (g 6) (9/g 2/8) = (((9:ℤ):ℝ)+1/8)/g 6 := hph.2
          _ = 73/g 6/8 := by ring
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,hc,hopen⟩)))))

#print axioms B_phase_of_active

/-- The actual B step has one of the exact coordinate opening phases above.
The maximum is supplied by `isMove_step`; equal maxima are preserved because
the conclusion reports the actual `step`, not a selected proxy. -/
theorem B_actual_maximum_phase {g : Fin 7 → ℝ} (hp : Root50Domain g) :
    step (readings g) (9/g 2/8)=9/g 2/8 ∨
    ∃ i : Fin 7,
      InWay (g i) (9/g 2/8) ∧
      ((B1 g ∧ i=1 ∧ step (readings g) (9/g 2/8)=9/g 1/8) ∨
       (B4 g ∧ i=4 ∧ step (readings g) (9/g 2/8)=17/g 4/8) ∨
       (B5a g ∧ i=5 ∧ step (readings g) (9/g 2/8)=17/g 5/8) ∨
       (B5b g ∧ i=5 ∧ step (readings g) (9/g 2/8)=25/g 5/8) ∨
       (B6a g ∧ i=6 ∧ step (readings g) (9/g 2/8)=57/g 6/8) ∨
       (B6b g ∧ i=6 ∧ step (readings g) (9/g 2/8)=65/g 6/8) ∨
       (B6c g ∧ i=6 ∧ step (readings g) (9/g 2/8)=73/g 6/8)) := by
  rcases B_actual_step_confined hp with hfix | ⟨i,hi,hway,hstep⟩
  · exact Or.inl hfix
  · have hph := B_phase_of_active hp i hway
    rcases hph with h1 | h4 | h5a | h5b | h6a | h6b | h6c
    · rcases h1 with ⟨rfl,hband,hopen⟩
      exact Or.inr ⟨1,hway,Or.inl ⟨hband,rfl,hstep.trans hopen⟩⟩
    · rcases h4 with ⟨rfl,hband,hopen⟩
      exact Or.inr ⟨4,hway,Or.inr (Or.inl ⟨hband,rfl,hstep.trans hopen⟩)⟩
    · rcases h5a with ⟨rfl,hband,hopen⟩
      exact Or.inr ⟨5,hway,Or.inr (Or.inr (Or.inl ⟨hband,rfl,hstep.trans hopen⟩))⟩
    · rcases h5b with ⟨rfl,hband,hopen⟩
      exact Or.inr ⟨5,hway,Or.inr (Or.inr (Or.inr (Or.inl ⟨hband,rfl,hstep.trans hopen⟩)))⟩
    · rcases h6a with ⟨rfl,hband,hopen⟩
      exact Or.inr ⟨6,hway,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hband,rfl,hstep.trans hopen⟩))))⟩
    · rcases h6b with ⟨rfl,hband,hopen⟩
      exact Or.inr ⟨6,hway,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hband,rfl,hstep.trans hopen⟩)))))⟩
    · rcases h6c with ⟨rfl,hband,hopen⟩
      exact Or.inr ⟨6,hway,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hband,rfl,hstep.trans hopen⟩)))))⟩

#print axioms B_actual_maximum_phase

end N8Review.Root50BPhaseWindowsDec4V12
