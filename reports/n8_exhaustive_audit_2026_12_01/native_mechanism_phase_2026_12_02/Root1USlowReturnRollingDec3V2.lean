import Root1ResidualJoinDec3V3
import Root1Cell0RollingDec3V2
import ClaudeRoot1NextDec3ReachabilityV2

/-! Rules 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.
[PROVISIONAL: covering] Under the exact actual X/Y history, when U=65/g6 is
selected from Y and the complementary slow2 face makes x2 active at U, the
next actual move is forced to the opening 9/g1 if x1 is active, and otherwise
to 9/g2. Ties g1=g2 are retained as simultaneous latest setters. The x3
reader is additionally shown clear at either resulting slow landing. Later
x4/x5/x6 interactions are not resolved here. -/
namespace N8Review.Root1USlowReturnRollingDec3V2

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529Phases
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1NextTailV2
open N8Review.Root1Cell0RollingDec3V2

/-- At U, an active x1 has its lap-1 opening at 9/g1. -/
theorem U_x1_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h1 : 7*g 6 < 65*g 1) :
    InWay (g 1) (65/g 6/8) ∧ nextOpening (g 1) (65/g 6/8) = 9/g 1/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 1) (C := 65) (q := g 6)
    (by linarith : (0:ℝ)<g 6) 1
    (by norm_num; exact h1)
    (by norm_num; nlinarith)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 1) (65/g 6/8) = (((1:ℤ):ℝ)+1/8)/g 1 := h.2
       _ = 9/g 1/8 := by ring

/-- At U, an active x2 has its lap-1 opening at 9/g2. -/
theorem U_x2_phase {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h2 : 7*g 6 < 65*g 2) :
    InWay (g 2) (65/g 6/8) ∧ nextOpening (g 2) (65/g 6/8) = 9/g 2/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 2) (C := 65) (q := g 6)
    (by linarith : (0:ℝ)<g 6) 1
    (by norm_num; exact h2)
    (by norm_num; nlinarith)
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 2) (65/g 6/8) = (((1:ℤ):ℝ)+1/8)/g 2 := h.2
       _ = 9/g 2/8 := by ring

/-- All non-slow readers are clear at U once its actual-entry x4 face is clear. -/
theorem U_clear_except_slow {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (h4 : 65*g 4 ≤ 15*g 6)
    (i : Fin 7) (hi1 : i ≠ 1) (hi2 : i ≠ 2) :
    (1/8:ℝ) ≤ distInt (g i*(65/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(65/g 6/8))
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  · exact (hi1 rfl).elim
  · exact (hi2 rfl).elim
  · change (1/8:ℝ) ≤ distInt (g 3*(65/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(65/g 6/8))
    apply ratio_clear hpos 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(65/g 6/8))
    apply ratio_clear hpos 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(65/g 6/8))
    apply ratio_clear hpos 8 <;> norm_num <;> linarith

/-- If x1 is active at U, both slow readers are active and x1 has the latest
opening 9/g1 (or ties x2 when g1=g2). -/
theorem U_move_to_V1 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h4 : 65*g 4 ≤ 15*g 6) (h1 : 7*g 6 < 65*g 1) :
    IsMove (readings g) (65/g 6/8) (9/g 1/8) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h1p := U_x1_phase hp0 h1
  have h2active : 7*g 6 < 65*g 2 := by nlinarith [h12]
  have h2p := U_x2_phase hp0 h2active
  apply parent_move_of_latest_candidate (R := 65/g 6) (T := 9/g 1) 1 h1p.1 ?_ h1p.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  by_cases hi1 : i = 1
  · subst i
    rw [h1p.2]
  · by_cases hi2 : i = 2
    · subst i
      rw [h2p.2]
      have hcmp : 9/g 2 ≤ 9/g 1 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 2) (by linarith : (0:ℝ)<g 1)]
        linarith
      exact div_le_div_of_nonneg_right hcmp (by norm_num)
    · exact ((not_lt_of_ge (U_clear_except_slow hp0 h4 i hi1 hi2)) hw).elim

/-- If x1 is clear at U and x2 is active, x2 is the sole remaining blocker;
its actual next opening is 9/g2. The equality face for x1 is included here. -/
theorem U_move_to_V2 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h4 : 65*g 4 ≤ 15*g 6) (h1clear : 65*g 1 ≤ 7*g 6)
    (h2 : 7*g 6 < 65*g 2) :
    IsMove (readings g) (65/g 6/8) (9/g 2/8) := by
  have hp0 := hp
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hpos : (0:ℝ)<g 6 := by linarith
  have h1clearDist : (1/8:ℝ) ≤ distInt (g 1*(65/g 6/8)) := by
    apply ratio_clear hpos 0 <;> norm_num <;> linarith
  have h2p := U_x2_phase hp0 h2
  apply parent_move_of_unique_blocker (R := 65/g 6) (T := 9/g 2) 2 h2p.1 ?_ h2p.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw
  by_cases hi2 : i = 2
  · subst i
    exact hi.symm
  · by_cases hi1 : i = 1
    · subst i
      exact ((not_lt_of_ge h1clearDist) hw).elim
    · exact ((not_lt_of_ge (U_clear_except_slow hp0 h4 i hi1 hi2)) hw).elim

/-- Every actual X->Y entry branch puts x3 clear at Y, supplying the
shared Y-core clearance required by the paid actual Y selector. -/
theorem y_core_clear_from_actual_entry {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hEntry : YEntry g) : 9*g 5 ≤ 17*g 3 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases hEntry with ⟨h5, _⟩ | ⟨_, hZ, _⟩ | ⟨hW, _, hWsel⟩
  · exact h5.2.le
  · nlinarith [hZ.2, h5u, h6l]
  · nlinarith [hW.2, hWsel]

/-- The exact actual history from Y to U, followed by the forced slow-reader
handover at U on the complementary x2-active face. The shared Y-core condition
is derived from the actual X/Y entry alternatives, not supplied separately. -/
theorem actual_Y_to_U_then_slow_handover {g : Fin 7 → ℝ}
    (hp : Root1Domain g) (hR : ReachesX g) (hEntry : YEntry g)
    (h1clearY : 17*g 1 ≤ 7*g 5) (h2clearY : 17*g 2 ≤ 7*g 5)
    (h8 : 63*g 5 < 17*g 6) (h2activeU : 7*g 6 < 65*g 2) :
    IsMove (readings g) (17/g 5/8) (65/g 6/8) ∧
    ((7*g 6 < 65*g 1 ∧ IsMove (readings g) (65/g 6/8) (9/g 1/8)) ∨
     (65*g 1 ≤ 7*g 6 ∧ IsMove (readings g) (65/g 6/8) (9/g 2/8))) := by
  have h53 := y_core_clear_from_actual_entry hp hEntry
  have hYmove := rn_Y_move_to_U hp h53 h1clearY h2clearY h8
  have h4clear := actual_Y_entry_U_x4_clear hR hEntry h8
  by_cases h1active : 7*g 6 < 65*g 1
  · exact ⟨hYmove, Or.inl ⟨h1active, U_move_to_V1 hp h4clear h1active⟩⟩
  · have h1clearU : 65*g 1 ≤ 7*g 6 := le_of_not_gt h1active
    exact ⟨hYmove, Or.inr ⟨h1clearU, U_move_to_V2 hp h4clear h1clearU h2activeU⟩⟩

/-- At either slow landing after this actual U event, x3 is clear: the X5 and W
entry branches force its upper clearance face, while Z entry is incompatible
with active U. -/
theorem x3_clear_at_slow_landing {g : Fin 7 → ℝ} {s : ℝ}
    (hp : Root1Domain g) (hEntry : YEntry g)
    (h8 : 63*g 5 < 17*g 6) (hslowU : 7*g 6 < 65*s)
    (hslo : 2 ≤ s) (hshi : s ≤ 3) :
    (1/8:ℝ) ≤ distInt (g 3*(9/s/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hupper : 9*g 3 ≤ 15*s := by
    rcases hEntry with ⟨h5, _⟩ | ⟨_, _, hZ⟩ | ⟨hW, _, _⟩
    · have hx : 315*g 3 < 51*g 6 := by nlinarith [h5.1, h8]
      have hs : 51*g 6 < 525*s := by nlinarith [hslowU]
      nlinarith [hx, hs]
    · exfalso
      have hz : 945*g 6 < 3087*g 5 := by nlinarith [hZ]
      have hu : 3087*g 5 < 833*g 6 := by nlinarith [h8]
      nlinarith [hz, hu]
    · have hw : 495*g 3 < 81*g 6 := by nlinarith [hW.1]
      have hs : 81*g 6 < 825*s := by nlinarith [hslowU]
      nlinarith [hw, hs]
  have hpos : (0:ℝ)<s := by linarith
  apply ratio_clear hpos 1 <;> norm_num <;> linarith

#print axioms U_x1_phase
#print axioms U_x2_phase
#print axioms U_clear_except_slow
#print axioms U_move_to_V1
#print axioms U_move_to_V2
#print axioms y_core_clear_from_actual_entry
#print axioms actual_Y_to_U_then_slow_handover
#print axioms x3_clear_at_slow_landing
end N8Review.Root1USlowReturnRollingDec3V2
