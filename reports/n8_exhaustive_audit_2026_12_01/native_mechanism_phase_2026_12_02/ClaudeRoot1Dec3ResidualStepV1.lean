import ClaudeRoot1Dec3HandoverV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03). NOT compiled here; root owns the
compiler. Depends on `ClaudeRoot1Dec3HandoverV1` (also uncompiled).

Scope: one rung into the residual `ReachesX ∧ ¬XClear` of the main theorem.
When x5 is the blocker at X (15*g3 < 9*g5 < 17*g3, i.e. x5 within 1/8 of its
second lap), its next opening is Y = 17/g5: the lap-2 exit of x5, the same
blocked-reader exit law. The general X → Y phase lemma is proved on all of
Root1Domain; the Y fixed point is proved only on the exact open box `BoxXY`.
-/

namespace N8Review.ClaudeRoot1Dec3ResidualStep

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover

theorem r1_X_x5_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3) :
    InWay (g 5) (9/g 3/8) ∧ nextOpening (g 5) (9/g 3/8) = 17/g 5/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 5) (C := 9) (q := g 3)
    (by linarith : (0:ℝ)<g 3) 2 (by norm_num; linarith [hz.1]) (by norm_num; linarith [hz.2])
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 5) (9/g 3/8) = (((2:ℤ):ℝ)+1/8)/g 5 := h.2
       _ = 17/g 5/8 := by ring

/-- Actual handover X → Y when x5 is the only blocker at X. -/
theorem r1_X_move_to_Y {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3)
    (hn1 : ¬(47*g 3 < 9*g 6 ∧ 9*g 6 < 49*g 3))
    (hn2 : ¬(55*g 3 < 9*g 6 ∧ 9*g 6 < 57*g 3)) :
    IsMove (readings g) (9/g 3/8) (17/g 5/8) := by
  have h5 := r1_X_x5_phase hp hz
  apply parent_move_of_unique_blocker (R := 9/g 3) (T := 17/g 5) 5 h5.1 ?_ h5.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi5 : i = 5
  · subst i; exact hi.symm
  · rw [← hi] at hw
    by_cases hi6 : i = 6
    · subst i; exact ((not_lt_of_ge (r1_X_x6_clear hp hn1 hn2)) hw).elim
    · exact ((not_lt_of_ge (r1_X_clear_core hp i hi5 hi6)) hw).elim

/-- Exact open box: word S→E→F→A→X→Y, fixed at Y = 17/g5. In the complement
of the V4 guards, and in the residual of `root1_cascade_fixes`. -/
def BoxXY (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧ 12/5 < g 1 ∧ g 1 < 5/2 ∧ 27/10 < g 2 ∧ g 2 < 14/5 ∧
  439/100 < g 3 ∧ g 3 < 441/100 ∧ 137/25 < g 4 ∧ g 4 < 138/25 ∧
  369/50 < g 5 ∧ g 5 < 371/50 ∧ 1279/50 < g 6 ∧ g 6 < 1281/50

theorem boxXY_facts {g : Fin 7 → ℝ} (hb : BoxXY g) :
    Root1Domain g ∧ ReachesX g ∧ ¬ XClear g ∧ 7*g 4 < 9*g 3 ∧
    step (readings g) (1/8) = 9/g 5/8 ∧
    step (readings g) (9/g 5/8) = 33/g 6/8 ∧
    step (readings g) (33/g 6/8) = 9/g 4/8 ∧
    step (readings g) (9/g 4/8) = 9/g 3/8 ∧
    step (readings g) (9/g 3/8) = 17/g 5/8 ∧
    step (readings g) (17/g 5/8) = 17/g 5/8 := by
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  have hp : Root1Domain g := by
    refine ⟨h0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have htopE : 31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5 := ⟨by linarith, by linarith⟩
  have hFA : 7*g 6 < 33*g 4 := by linarith
  have hz5 : 15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3 := ⟨by linarith, by linarith⟩
  have hn1 : ¬(47*g 3 < 9*g 6 ∧ 9*g 6 < 49*g 3) := by
    rintro ⟨ha, hc⟩; linarith
  have hn2 : ¬(55*g 3 < 9*g 6 ∧ 9*g 6 < 57*g 3) := by
    rintro ⟨ha, hc⟩; linarith
  have hY : step (readings g) (17/g 5/8) = 17/g 5/8 := by
    have hpos : (0:ℝ) < g 5 := by linarith
    apply parent_step_eq_of_clear (R := 17/g 5)
    intro i
    apply not_lt_of_ge
    fin_cases i
    · change (1/8:ℝ) ≤ distInt (g 0*(17/g 5/8))
      apply ratio_clear hpos 0 <;> norm_num <;> linarith
    · change (1/8:ℝ) ≤ distInt (g 1*(17/g 5/8))
      apply ratio_clear hpos 0 <;> norm_num <;> linarith
    · change (1/8:ℝ) ≤ distInt (g 2*(17/g 5/8))
      apply ratio_clear hpos 0 <;> norm_num <;> linarith
    · change (1/8:ℝ) ≤ distInt (g 3*(17/g 5/8))
      apply ratio_clear hpos 1 <;> norm_num <;> linarith
    · change (1/8:ℝ) ≤ distInt (g 4*(17/g 5/8))
      apply ratio_clear hpos 1 <;> norm_num <;> linarith
    · change (1/8:ℝ) ≤ distInt (g 5*(17/g 5/8))
      apply ratio_clear hpos 2 <;> norm_num <;> linarith
    · change (1/8:ℝ) ≤ distInt (g 6*(17/g 5/8))
      apply ratio_clear hpos 7 <;> norm_num <;> linarith
  refine ⟨hp, ⟨by linarith, Or.inr ⟨htopE.1, htopE.2, hFA⟩,
      Or.inl ⟨by linarith, by linarith⟩⟩,
    fun h => h.1 hz5, by linarith,
    r1_start_step_to_E hp (by linarith),
    parent_step_eq_of_move (R := 9/g 5) (T := 33/g 6)
      (r1_E_move_to_F hp (by linarith) htopE),
    parent_step_eq_of_move (R := 33/g 6) (T := 9/g 4)
      (r1_F_move_to_A hp htopE.2 hFA),
    parent_step_eq_of_move (R := 9/g 4) (T := 9/g 3)
      (r1_A_move_to_X hp (by linarith) (by linarith)),
    parent_step_eq_of_move (R := 9/g 3) (T := 17/g 5)
      (r1_X_move_to_Y hp hz5 hn1 hn2),
    hY⟩

theorem boxXY_cascade_fixes {g : Fin 7 → ℝ} (hb : BoxXY g) :
    CascadeFixes (readings g) (1/8) := by
  obtain ⟨_, _, _, _, hS, hE, hF, hA, hX, hY⟩ := boxXY_facts hb
  exact r1_fixes_after_five_moves hS hE hF hA hX hY

#print axioms r1_X_x5_phase
#print axioms r1_X_move_to_Y
#print axioms boxXY_facts
#print axioms boxXY_cascade_fixes

end N8Review.ClaudeRoot1Dec3ResidualStep
