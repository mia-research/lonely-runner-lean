import ClaudeRoot1NextDec3SelectorV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03). NOT compiled here; root owns the compiler.
V2 of ClaudeRoot1NextDec3LandingV1 (kept, uncredited): the only change is
`le_of_not_lt` (absent in the pinned Mathlib) -> `le_of_not_gt` at 2 sites, and
a fresh namespace so V1 and V2 can never collide.

Landings after a blocked X, as actual native steps on Root1Domain.
Z = 49/g6: x0..x4, x6 clear given the Z band; x5 blocked iff 15g6 < 49g5
  (lap 2, opening 17/g5 = Y).
W = 57/g6: x0..x4, x6 clear given 9g6 ≤ 57g3; x5 blocked iff 57g5 < 17g6.
Y = 17/g5: given 9g5 ≤ 17g3, x0, x3, x4, x5 clear; x1/x2 blocked iff
  7g5 < 17gi (lap 1, opening 9/gi); x6 lap 7 (opening 57/g6) or lap 8 (65/g6).
-/

namespace N8Review.ClaudeRoot1NextLandingV2

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector

/-! ## Z = 49/g6 -/

theorem rn_Z_clear_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hZ : ZBand g)
    (i : Fin 7) (hi5 : i ≠ 5) : (1/8:ℝ) ≤ distInt (g i*(49/g 6/8)) := by
  have hZ2 : 9*g 6 < 49*g 3 := hZ.2
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(49/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(49/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(49/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(49/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(49/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · exact (hi5 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 6*(49/g 6/8))
    apply ratio_clear hpos 6 <;> norm_num <;> linarith

theorem rn_Z_x5_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : 49*g 5 ≤ 15*g 6) : (1/8:ℝ) ≤ distInt (g 5*(49/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 6) 1 <;> norm_num <;> linarith

theorem rn_Z_x5_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : 15*g 6 < 49*g 5) :
    InWay (g 5) (49/g 6/8) ∧ nextOpening (g 5) (49/g 6/8) = 17/g 5/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 5) (C := 49) (q := g 6)
    (by linarith : (0:ℝ)<g 6) 2 (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 5) (49/g 6/8) = (((2:ℤ):ℝ)+1/8)/g 5 := hh.2
       _ = 17/g 5/8 := by ring

theorem rn_Z_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hZ : ZBand g)
    (h : 49*g 5 ≤ 15*g 6) : step (readings g) (49/g 6/8) = 49/g 6/8 := by
  apply parent_step_eq_of_clear (R := 49/g 6)
  intro i
  apply not_lt_of_ge
  by_cases hi5 : i = 5
  · subst i; exact rn_Z_x5_clear hp h
  · exact rn_Z_clear_core hp hZ i hi5

theorem rn_Z_move_to_Y {g : Fin 7 → ℝ} (hp : Root1Domain g) (hZ : ZBand g)
    (h : 15*g 6 < 49*g 5) : IsMove (readings g) (49/g 6/8) (17/g 5/8) := by
  have h5 := rn_Z_x5_phase hp h
  apply parent_move_of_unique_blocker (R := 49/g 6) (T := 17/g 5) 5 h5.1 ?_ h5.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi5 : i = 5
  · subst i; exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (rn_Z_clear_core hp hZ i hi5)) hw).elim

/-! ## W = 57/g6 -/

theorem rn_W_clear_core {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h3 : 9*g 6 ≤ 57*g 3) (i : Fin 7) (hi5 : i ≠ 5) :
    (1/8:ℝ) ≤ distInt (g i*(57/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(57/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(57/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(57/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(57/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(57/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · exact (hi5 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 6*(57/g 6/8))
    apply ratio_clear hpos 7 <;> norm_num <;> linarith

theorem rn_W_x5_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : 17*g 6 ≤ 57*g 5) : (1/8:ℝ) ≤ distInt (g 5*(57/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 6) 2 <;> norm_num <;> linarith

theorem rn_W_x5_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : 57*g 5 < 17*g 6) :
    InWay (g 5) (57/g 6/8) ∧ nextOpening (g 5) (57/g 6/8) = 17/g 5/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 5) (C := 57) (q := g 6)
    (by linarith : (0:ℝ)<g 6) 2 (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 5) (57/g 6/8) = (((2:ℤ):ℝ)+1/8)/g 5 := hh.2
       _ = 17/g 5/8 := by ring

theorem rn_W_step_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h3 : 9*g 6 ≤ 57*g 3) (h : 17*g 6 ≤ 57*g 5) :
    step (readings g) (57/g 6/8) = 57/g 6/8 := by
  apply parent_step_eq_of_clear (R := 57/g 6)
  intro i
  apply not_lt_of_ge
  by_cases hi5 : i = 5
  · subst i; exact rn_W_x5_clear hp h
  · exact rn_W_clear_core hp h3 i hi5

theorem rn_W_move_to_Y {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h3 : 9*g 6 ≤ 57*g 3) (h : 57*g 5 < 17*g 6) :
    IsMove (readings g) (57/g 6/8) (17/g 5/8) := by
  have h5 := rn_W_x5_phase hp h
  apply parent_move_of_unique_blocker (R := 57/g 6) (T := 17/g 5) 5 h5.1 ?_ h5.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi5 : i = 5
  · subst i; exact hi.symm
  · rw [← hi] at hw
    exact ((not_lt_of_ge (rn_W_clear_core hp h3 i hi5)) hw).elim

/-! ## Y = 17/g5: phases -/

theorem rn_Y_clear_core {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h53 : 9*g 5 ≤ 17*g 3) (i : Fin 7)
    (hi1 : i ≠ 1) (hi2 : i ≠ 2) (hi6 : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(17/g 5/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 5 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(17/g 5/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi1 rfl).elim
  · exact (hi2 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 3*(17/g 5/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(17/g 5/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(17/g 5/8))
    apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · exact (hi6 rfl).elim

theorem rn_Y_x1_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : 17*g 1 ≤ 7*g 5) : (1/8:ℝ) ≤ distInt (g 1*(17/g 5/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 5) 0 <;> norm_num <;> linarith

theorem rn_Y_x2_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : 17*g 2 ≤ 7*g 5) : (1/8:ℝ) ≤ distInt (g 2*(17/g 5/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 5) 0 <;> norm_num <;> linarith

theorem rn_Y_x1_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : 7*g 5 < 17*g 1) :
    InWay (g 1) (17/g 5/8) ∧ nextOpening (g 1) (17/g 5/8) = 9/g 1/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 1) (C := 17) (q := g 5)
    (by linarith : (0:ℝ)<g 5) 1 (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 1) (17/g 5/8) = (((1:ℤ):ℝ)+1/8)/g 1 := hh.2
       _ = 9/g 1/8 := by ring

theorem rn_Y_x2_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : 7*g 5 < 17*g 2) :
    InWay (g 2) (17/g 5/8) ∧ nextOpening (g 2) (17/g 5/8) = 9/g 2/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 2) (C := 17) (q := g 5)
    (by linarith : (0:ℝ)<g 5) 1 (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 2) (17/g 5/8) = (((1:ℤ):ℝ)+1/8)/g 2 := hh.2
       _ = 9/g 2/8 := by ring

theorem rn_Y_x6_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hn7 : ¬(55*g 5 < 17*g 6 ∧ 17*g 6 < 57*g 5)) (h8 : 17*g 6 ≤ 63*g 5) :
    (1/8:ℝ) ≤ distInt (g 6*(17/g 5/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 5 := by linarith
  by_cases hle : 17*g 6 ≤ 55*g 5
  · apply ratio_clear hpos 6 <;> norm_num <;> linarith
  · have hhi : 57*g 5 ≤ 17*g 6 := by
      by_contra hh
      apply hn7
      constructor <;> linarith
    apply ratio_clear hpos 7 <;> norm_num <;> linarith

theorem rn_Y_x6_lap7_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : 55*g 5 < 17*g 6 ∧ 17*g 6 < 57*g 5) :
    InWay (g 6) (17/g 5/8) ∧ nextOpening (g 6) (17/g 5/8) = 57/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 6) (C := 17) (q := g 5)
    (by linarith : (0:ℝ)<g 5) 7 (by norm_num; linarith [h.1]) (by norm_num; linarith [h.2])
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 6) (17/g 5/8) = (((7:ℤ):ℝ)+1/8)/g 6 := hh.2
       _ = 57/g 6/8 := by ring

theorem rn_Y_x6_lap8_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : 63*g 5 < 17*g 6) :
    InWay (g 6) (17/g 5/8) ∧ nextOpening (g 6) (17/g 5/8) = 65/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 6) (C := 17) (q := g 5)
    (by linarith : (0:ℝ)<g 5) 8 (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 6) (17/g 5/8) = (((8:ℤ):ℝ)+1/8)/g 6 := hh.2
       _ = 65/g 6/8 := by ring

theorem rn_Y_x6_band_of_way {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hw : InWay (g 6) (17/g 5/8)) :
    (55*g 5 < 17*g 6 ∧ 17*g 6 < 57*g 5) ∨ 63*g 5 < 17*g 6 := by
  by_contra hn
  have hn7 : ¬(55*g 5 < 17*g 6 ∧ 17*g 6 < 57*g 5) := fun h => hn (Or.inl h)
  have h8 : 17*g 6 ≤ 63*g 5 := le_of_not_gt (fun h => hn (Or.inr h))
  exact (not_lt_of_ge (rn_Y_x6_clear hp hn7 h8)) hw

theorem rn_Y_x2_band_of_way {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hw : InWay (g 2) (17/g 5/8)) : 7*g 5 < 17*g 2 := by
  by_contra hn
  exact (not_lt_of_ge (rn_Y_x2_clear hp (le_of_not_gt hn))) hw

#print axioms rn_Z_clear_core
#print axioms rn_Z_x5_clear
#print axioms rn_Z_x5_phase
#print axioms rn_Z_step_fixed
#print axioms rn_Z_move_to_Y
#print axioms rn_W_clear_core
#print axioms rn_W_x5_clear
#print axioms rn_W_x5_phase
#print axioms rn_W_step_fixed
#print axioms rn_W_move_to_Y
#print axioms rn_Y_clear_core
#print axioms rn_Y_x1_clear
#print axioms rn_Y_x2_clear
#print axioms rn_Y_x1_phase
#print axioms rn_Y_x2_phase
#print axioms rn_Y_x6_clear
#print axioms rn_Y_x6_lap7_phase
#print axioms rn_Y_x6_lap8_phase
#print axioms rn_Y_x6_band_of_way
#print axioms rn_Y_x2_band_of_way

end N8Review.ClaudeRoot1NextLandingV2
