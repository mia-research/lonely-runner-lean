import Root1USlowReturnRollingDec3V2

/-! Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.
[PROVISIONAL: covering] Actual landing analysis after U=65/g6 selects a slow
reader s=g1 or g2. From the retained Y-clearance and U activity, x3, x5,
and x6 clear at V=9/s. At V1 (s=g1), x2 clears as well, leaving only x4
as a possible blocker. This file stages the common clearances and the V1
actual fixed-or-x4 move; it makes no claim about the later x4 landing.
-/
namespace N8Review.Root1USlowLandingRollingDec3V5

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Root1EndpointSlowTransfer
open N8Review.Root1USlowReturnRollingDec3V2
open N8Review.Root1ResidualJoinDec3V3
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.Root1Cell0RollingDec3V2

/-- At either actual slow landing, x5 is in the closed lap-2 clearance gap.
The two-sided bounds preserve the exact closed faces. -/
theorem slow_landing_x5_clear {g : Fin 7 → ℝ} {s : ℝ}
    (hp : Root1Domain g) (hs2 : s ≤ g 2) (h2Y : 17*g 2 ≤ 7*g 5)
    (h8 : 63*g 5 < 17*g 6) (hslow : 7*g 6 < 65*s) :
    (1/8:ℝ) ≤ distInt (g 5*(9/s/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hsp : (0:ℝ)<s := by nlinarith [hslow,h6l]
  have hlo : 17*s ≤ 9*g 5 := by nlinarith [h2Y,hs2,h1l,h1u,h2l,h2u]
  have hhi : 9*g 5 ≤ 23*s := by nlinarith [h8,hslow]
  apply ratio_clear hsp 2 <;> norm_num <;> linarith

/-- At either slow landing, x6 lies in closed lap-10 clearance. -/
theorem slow_landing_x6_clear {g : Fin 7 → ℝ} {s : ℝ}
    (hp : Root1Domain g) (hs2 : s ≤ g 2) (h2Y : 17*g 2 ≤ 7*g 5)
    (h8 : 63*g 5 < 17*g 6) (hslow : 7*g 6 < 65*s) :
    (1/8:ℝ) ≤ distInt (g 6*(9/s/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hsp : (0:ℝ)<s := by nlinarith [hslow,h6l]
  have hlo : 81*s ≤ 9*g 6 := by nlinarith [h2Y,hs2,h8]
  have hhi : 9*g 6 ≤ 87*s := by nlinarith [h8,hslow]
  apply ratio_clear hsp 10 <;> norm_num <;> linarith

/-- On the V1 landing s=g1, the other slow reader x2 also lies in the
closed lap-1 clearance gap. -/
theorem V1_x2_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2Y : 17*g 2 ≤ 7*g 5) (h8 : 63*g 5 < 17*g 6)
    (hslow1 : 7*g 6 < 65*g 1) :
    (1/8:ℝ) ≤ distInt (g 2*(9/g 1/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h1p : (0:ℝ)<g 1 := by linarith
  have hlo : 9*g 1 ≤ 9*g 2 := by nlinarith
  have hhi : 9*g 2 ≤ 15*g 1 := by nlinarith [h2Y,h8,hslow1]
  apply ratio_clear h1p 1 <;> norm_num <;> linarith

/-- The x4 reader at any slow landing is either clear or active in its exact
lap-2 zone. Equality at either boundary belongs to clearance. -/
theorem slow_landing_x4_clear_or_phase {g : Fin 7 → ℝ} {s : ℝ}
    (hp : Root1Domain g) (hs3 : s ≤ 3) (h4U : 65*g 4 ≤ 15*g 6)
    (hslow : 7*g 6 < 65*s) :
    (¬(15*s < 9*g 4 ∧ 9*g 4 < 17*s) ∧
      (1/8:ℝ) ≤ distInt (g 4*(9/s/8))) ∨
    (15*s < 9*g 4 ∧ 9*g 4 < 17*s ∧
      InWay (g 4) (9/s/8) ∧ nextOpening (g 4) (9/s/8) = 17/g 4/8) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hs : (0:ℝ)<s := by nlinarith [hslow,h6l]
  have hlo : 15*s ≤ 9*g 4 := by nlinarith [h4U,hslow,hs3]
  have hhi : 9*g 4 < 23*s := by nlinarith [h4U,hslow]
  by_cases hmid : 15*s < 9*g 4 ∧ 9*g 4 < 17*s
  · have hz := ratio_phase (d := g 4) (C := 9) (q := s) hs 2
      (by norm_num; linarith [hmid.1]) (by norm_num; linarith [hmid.2])
    refine Or.inr ⟨hmid.1,hmid.2,hz.1,?_⟩
    calc nextOpening (g 4) (9/s/8) = (((2:ℤ):ℝ)+1/8)/g 4 := hz.2
         _ = 17/g 4/8 := by ring
  · left
    refine ⟨hmid, ?_⟩
    by_cases hlow : 9*g 4 ≤ 15*s
    · apply ratio_clear hs 1 <;> norm_num <;> linarith
    · have hupper : 17*s ≤ 9*g 4 := by
        by_contra h
        exact hmid ⟨by linarith, by linarith⟩
      apply ratio_clear hs 2 <;> norm_num <;> linarith

/-- On the actual V1 branch, all readers except x4 clear. -/
theorem V1_clear_except_x4 {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hEntry : YEntry g)
    (h2Y : 17*g 2 ≤ 7*g 5) (h8 : 63*g 5 < 17*g 6)
    (hslow1 : 7*g 6 < 65*g 1) :
    ∀ i : Fin 7, i ≠ 4 → (1/8:ℝ) ≤ distInt (g i*(9/g 1/8)) := by
  have h4U := actual_Y_entry_U_x4_clear hR hEntry h8
  intro i hi4
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(9/g 1/8))
    have hs : (0:ℝ)<g 1 := by rcases hp with ⟨_,h1l,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; linarith
    apply ratio_clear hs 0 <;> norm_num <;> rcases hp with ⟨_,h1l,h1u,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(9/g 1/8))
    have hs : (0:ℝ)<g 1 := by rcases hp with ⟨_,h1l,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; linarith
    apply ratio_clear hs 1 <;> norm_num <;> rcases hp with ⟨_,h1l,h1u,_,_,_,_,_,_,_,_,_,_,_,_⟩ <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(9/g 1/8))
    exact V1_x2_clear hp h2Y h8 hslow1
  · change (1/8:ℝ) ≤ distInt (g 3*(9/g 1/8))
    have hs : 2 ≤ g 1 := by rcases hp with ⟨_,h1l,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; exact h1l
    exact x3_clear_at_slow_landing hp hEntry h8 hslow1 hs (by rcases hp with ⟨_,_,h1u,_,_,_,_,_,_,_,_,_,_,_,_⟩; linarith)
  · exact (hi4 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 5*(9/g 1/8))
    exact slow_landing_x5_clear hp (by rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h12,_⟩; exact h12) h2Y h8 hslow1
  · change (1/8:ℝ) ≤ distInt (g 6*(9/g 1/8))
    exact slow_landing_x6_clear hp (by rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h12,_⟩; exact h12) h2Y h8 hslow1

/-- Actual V1 selector: either the landing is fixed, or x4 alone forces its
actual lap-2 opening. -/
theorem V1_actual_fixed_or_x4_move {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hEntry : YEntry g)
    (h2Y : 17*g 2 ≤ 7*g 5) (h8 : 63*g 5 < 17*g 6)
    (hslow1 : 7*g 6 < 65*g 1) :
    (step (readings g) (9/g 1/8) = 9/g 1/8) ∨
    IsMove (readings g) (9/g 1/8) (17/g 4/8) := by
  have hrest := V1_clear_except_x4 hp hR hEntry h2Y h8 hslow1
  have h4U := actual_Y_entry_U_x4_clear hR hEntry h8
  have hs3 : g 1 ≤ 3 := by rcases hp with ⟨_,_,h1u,_,_,_,_,_,_,_,_,_,_,_,_⟩; exact h1u
  have hx4 := slow_landing_x4_clear_or_phase hp hs3 h4U hslow1
  rcases hx4 with ⟨hnot, hclear⟩ | ⟨_, _, hway, hopen⟩
  · left
    apply parent_step_eq_of_clear (R := 9/g 1)
    intro i
    by_cases hi : i = 4
    · subst i
      exact not_lt_of_ge hclear
    · exact not_lt_of_ge (hrest i hi)
  · right
    apply parent_move_of_unique_blocker (R := 9/g 1) (T := 17/g 4) 4 hway ?_ hopen
    intro d hd hw
    obtain ⟨i, hi⟩ := reading_index_of_mem hd
    by_cases hi4 : i = 4
    · subst i
      exact hi.symm
    · rw [← hi] at hw
      exact ((not_lt_of_ge (hrest i hi4)) hw).elim

#print axioms slow_landing_x5_clear
#print axioms slow_landing_x6_clear
#print axioms V1_x2_clear
#print axioms slow_landing_x4_clear_or_phase
#print axioms V1_clear_except_x4
#print axioms V1_actual_fixed_or_x4_move
end N8Review.Root1USlowLandingRollingDec3V5
