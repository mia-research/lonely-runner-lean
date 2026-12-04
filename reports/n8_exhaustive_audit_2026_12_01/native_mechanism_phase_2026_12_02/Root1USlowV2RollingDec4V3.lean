import Root1USlowLandingRollingDec3V5

/-! Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.
[PROVISIONAL: covering] Conditional on the exact incoming E guard
`7*g5 < 9*g4`, the actual V2 landing has x4 clear. The prior actual-history
bounds clear x0,x2,x3,x5,x6 there; x1 is the sole possible blocker. This
module returns an actual fixed step or the actual x1 opening, preserving the
strict active band and its clear equality faces. -/
namespace N8Review.Root1USlowV2RollingDec4V3

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.Root1USlowReturnRollingDec3V2
open N8Review.Root1USlowLandingRollingDec3V5
open N8Review.Root1Cell0RollingDec3V2

/-- The other slow reader x2 is at the closed lap-1 boundary at V2. -/
theorem V2_x2_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) :
    (1/8:ℝ) ≤ distInt (g 2*(9/g 2/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply ratio_clear (by linarith : (0:ℝ)<g 2) 1 <;> norm_num <;> linarith

/-- x4 clears at V2 from the strict incoming E guard and the actual U-entry
x4 face. The inequalities are closed at V2, so equality is clearance. -/
theorem V2_x4_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2Y : 17*g 2 ≤ 7*g 5) (hE : 7*g 5 < 9*g 4)
    (h4U : 65*g 4 ≤ 15*g 6) (hslow2 : 7*g 6 < 65*g 2) :
    (1/8:ℝ) ≤ distInt (g 4*(9/g 2/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hlo : 17*g 2 ≤ 9*g 4 := by nlinarith [h2Y,hE]
  have hhi : 9*g 4 ≤ 23*g 2 := by nlinarith [h4U,hslow2]
  apply ratio_clear (by linarith : (0:ℝ)<g 2) 2 <;> norm_num <;> linarith

/-- Exact x1 phase at V2: it is active only in the open lap-1 band; otherwise
both boundary faces are assigned to clearance. -/
theorem V2_x1_clear_or_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) :
    (¬(7*g 2 < 9*g 1 ∧ 9*g 1 < 9*g 2) ∧
      (1/8:ℝ) ≤ distInt (g 1*(9/g 2/8))) ∨
    (7*g 2 < 9*g 1 ∧ 9*g 1 < 9*g 2 ∧
      InWay (g 1) (9/g 2/8) ∧ nextOpening (g 1) (9/g 2/8) = 9/g 1/8) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases hband : 7*g 2 < 9*g 1 ∧ 9*g 1 < 9*g 2
  · have hz := ratio_phase (d := g 1) (C := 9) (q := g 2)
      (by linarith : (0:ℝ)<g 2) 1 (by norm_num; exact hband.1)
      (by norm_num; exact hband.2)
    refine Or.inr ⟨hband.1,hband.2,hz.1,?_⟩
    calc nextOpening (g 1) (9/g 2/8) = (((1:ℤ):ℝ)+1/8)/g 1 := hz.2
         _ = 9/g 1/8 := by ring
  · left
    refine ⟨hband, ?_⟩
    by_cases hlow : 9*g 1 ≤ 7*g 2
    · apply ratio_clear (by linarith : (0:ℝ)<g 2) 0 <;> norm_num <;> linarith
    · have heq : 9*g 1 = 9*g 2 := by
        have hle : 9*g 1 ≤ 9*g 2 := by nlinarith [h12]
        by_contra hne
        have hgt : 9*g 1 < 9*g 2 := lt_of_le_of_ne hle hne
        exact hband ⟨by linarith, hgt⟩
      apply ratio_clear (by linarith : (0:ℝ)<g 2) 1 <;> norm_num <;> linarith

/-- On the actual-history V2 domain, only x1 can be in the way. -/
theorem V2_clear_except_x1 {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hEntry : YEntry g)
    (h2Y : 17*g 2 ≤ 7*g 5) (h8 : 63*g 5 < 17*g 6)
    (hE : 7*g 5 < 9*g 4) (hslow2 : 7*g 6 < 65*g 2) :
    ∀ i : Fin 7, i ≠ 1 →
      (1/8:ℝ) ≤ distInt (g i*(9/g 2/8)) := by
  have h4U := actual_Y_entry_U_x4_clear hR hEntry h8
  intro i hi1
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 2/8))
    have hs : (0:ℝ)<g 2 := by rcases hp with ⟨_,_,_,h2l,_,_,_,_,_,_,_,_,_,_,_⟩; linarith
    apply ratio_clear hs 0 <;> norm_num <;> rcases hp with ⟨_,_,_,h2l,h2u,_,_,_,_,_,_,_,_,_,_⟩ <;> linarith
  · exact (hi1 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 2/8))
    exact V2_x2_clear hp
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 2/8))
    have hslo : 2 ≤ g 2 := by rcases hp with ⟨_,_,_,h2l,_,_,_,_,_,_,_,_,_,_,_⟩; exact h2l
    have hshi : g 2 ≤ 3 := by rcases hp with ⟨_,_,_,_,h2u,_,_,_,_,_,_,_,_,_,_⟩; linarith
    exact x3_clear_at_slow_landing hp hEntry h8 hslow2 hslo hshi
  · change (1/8:ℝ) ≤ distInt (g 4*(9/g 2/8))
    exact V2_x4_clear hp (h2Y) hE h4U hslow2
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 2/8))
    exact slow_landing_x5_clear hp le_rfl h2Y h8 hslow2
  · change (1/8:ℝ) ≤ distInt (g 6*(9/g 2/8))
    exact slow_landing_x6_clear hp le_rfl h2Y h8 hslow2

/-- Actual V2 selector: fixed, or a unique x1 blocker whose next opening is
9/g1. The x1 tie faces are clear and do not get assigned an invented branch. -/
theorem V2_actual_fixed_or_x1_move {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hEntry : YEntry g)
    (h2Y : 17*g 2 ≤ 7*g 5) (h8 : 63*g 5 < 17*g 6)
    (hE : 7*g 5 < 9*g 4) (h1clearU : 65*g 1 ≤ 7*g 6)
    (hslow2 : 7*g 6 < 65*g 2) :
    IsMove (readings g) (65/g 6/8) (9/g 2/8) ∧
    ((step (readings g) (9/g 2/8) = 9/g 2/8) ∨
     IsMove (readings g) (9/g 2/8) (9/g 1/8)) := by
  have h4U := actual_Y_entry_U_x4_clear hR hEntry h8
  have hUmove := U_move_to_V2 hp h4U h1clearU hslow2
  have hrest := V2_clear_except_x1 hp hR hEntry h2Y h8 hE hslow2
  have hx1 := V2_x1_clear_or_phase hp
  have hnext : (step (readings g) (9/g 2/8) = 9/g 2/8) ∨
      IsMove (readings g) (9/g 2/8) (9/g 1/8) := by
    rcases hx1 with ⟨hnot, hclear⟩ | ⟨_, _, hway, hopen⟩
    · left
      apply parent_step_eq_of_clear (R := 9/g 2)
      intro i
      by_cases hi : i = 1
      · subst i
        exact not_lt_of_ge hclear
      · exact not_lt_of_ge (hrest i hi)
    · right
      apply parent_move_of_unique_blocker (R := 9/g 2) (T := 9/g 1) 1 hway ?_ hopen
      intro d hd hw
      obtain ⟨i, hi⟩ := reading_index_of_mem hd
      by_cases hi1 : i = 1
      · subst i
        exact hi.symm
      · rw [← hi] at hw
        exact ((not_lt_of_ge (hrest i hi1)) hw).elim
  exact ⟨hUmove,hnext⟩

#print axioms V2_x2_clear
#print axioms V2_x4_clear
#print axioms V2_x1_clear_or_phase
#print axioms V2_clear_except_x1
#print axioms V2_actual_fixed_or_x1_move
end N8Review.Root1USlowV2RollingDec4V3
