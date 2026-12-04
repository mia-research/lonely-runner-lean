import ClaudeRoot1YSlow1Dec4PhaseV1

/-!
Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

First Y slow return, landings for two of the three actual entries.

W entry (A-direct, E; context `YSW`). The two candidates at 9/g1 exchange:
  * at 17/g4, x6 is in way iff 17g6 < 81g4 (reading in (79,81), since
    79g4 < 17g6 from A/W); otherwise clear (≤ 87).
  * at 81/g6, x4 is in way iff 81g4 < 17g6; otherwise clear; x5 clear
    (81g5 < 23g6 from E/A/W).
  So the cascade ends at max(17/g4, 81/g6) within at most two moves.

X5 entry on the G route (context `YSXG`): at 17/g4 every reader is clear
(G puts x6 in [73,79]; E or F with G puts x5 below 23); at 81/g6 every
reader is clear (G puts x4 in [17,23]; x6 in (79,81) at 9/g1 with h1 puts x5
below 23). On G, 17/g4 < 81/g6 always.
-/

namespace N8Review.ClaudeRoot1YSlow1WG

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1NextTailV2
open N8Review.Root1Cell0RollingDec3V2
open N8Review.Root1USlowReturnRollingDec3V2
open N8Review.ClaudeRoot1YSlow1

/-! ## W entry -/

def YSW (g : Fin 7 → ℝ) : Prop :=
  55*g 3 < 9*g 6 ∧ 9*g 6 < 57*g 3 ∧ 57*g 5 < 17*g 6 ∧
  7*g 4 < 9*g 3 ∧ g 3 < g 4 ∧ 7*g 5 < 9*g 4

/-- W, at 17/g4 reached forward (9g4 ≤ 17g1): all readers but x6 clear. -/
theorem ysw_17_core {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : YSW g)
    (fwd : 9*g 4 ≤ 17*g 1) (i : Fin 7) (hi : i ≠ 6) :
    (1/8:ℝ) ≤ distInt (g i*(17/g 4/8)) := by
  obtain ⟨w1, w2, w5, a1, a2, e1⟩ := hw
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 4 := by linarith
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(17/g 4/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(17/g 4/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(17/g 4/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(17/g 4/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(17/g 4/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(17/g 4/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · exact (hi rfl).elim

/-- W, at 17/g4: x6 clear when 81g4 ≤ 17g6 (reading in [81, 87]). -/
theorem ysw_17_x6_clear {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : YSW g)
    (h : 81*g 4 ≤ 17*g 6) : (1/8:ℝ) ≤ distInt (g 6*(17/g 4/8)) := by
  obtain ⟨w1, w2, w5, a1, a2, e1⟩ := hw
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 4 := by linarith
  apply ratio_clear hq 10 <;> norm_num <;> linarith

/-- W, at 17/g4: x6 in way when 17g6 < 81g4 (reading in (79,81)). -/
theorem ysw_17_x6_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : YSW g)
    (h : 17*g 6 < 81*g 4) :
    InWay (g 6) (17/g 4/8) ∧ nextOpening (g 6) (17/g 4/8) = 81/g 6/8 := by
  obtain ⟨w1, w2, w5, a1, a2, e1⟩ := hw
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 4 := by linarith
  have hz := ratio_phase (d := g 6) (C := 17) (q := g 4) hq 10
    (by norm_num; linarith) (by norm_num; linarith)
  refine ⟨hz.1, ?_⟩
  calc nextOpening (g 6) (17/g 4/8) = (((10:ℤ):ℝ)+1/8)/g 6 := hz.2
       _ = 81/g 6/8 := by ring

theorem ysw_17_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : YSW g)
    (fwd : 9*g 4 ≤ 17*g 1) (h : 81*g 4 ≤ 17*g 6) :
    step (readings g) (17/g 4/8) = 17/g 4/8 := by
  apply parent_step_eq_of_clear (R := 17/g 4)
  intro i
  by_cases hi : i = 6
  · subst i
    exact not_lt_of_ge (ysw_17_x6_clear hp hw h)
  · exact not_lt_of_ge (ysw_17_core hp hw fwd i hi)

theorem ysw_17_move {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : YSW g)
    (fwd : 9*g 4 ≤ 17*g 1) (h : 17*g 6 < 81*g 4) :
    IsMove (readings g) (17/g 4/8) (81/g 6/8) := by
  have hz := ysw_17_x6_phase hp hw h
  have hrest := ysw_17_core hp hw fwd
  apply parent_move_of_unique_blocker (R := 17/g 4) (T := 81/g 6) 6 hz.1 ?_ hz.2
  intro d hd hwy
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi6 : i = 6
  · subst i
    exact hi.symm
  · rw [← hi] at hwy
    exact ((not_lt_of_ge (hrest i hi6)) hwy).elim

/-- W, at 81/g6 reached forward (9g6 ≤ 81g1) with 17g6 ≤ 81g4: all clear.
x5: 81g5 < 21.92g6 from E/A/W (g5 < 729g6/2695). -/
theorem ysw_81_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : YSW g)
    (fwd : 9*g 6 ≤ 81*g 1) (h : 17*g 6 ≤ 81*g 4) :
    step (readings g) (81/g 6/8) = 81/g 6/8 := by
  obtain ⟨w1, w2, w5, a1, a2, e1⟩ := hw
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 6 := by linarith
  apply parent_step_eq_of_clear (R := 81/g 6)
  intro i
  apply not_lt_of_ge
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(81/g 6/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(81/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(81/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(81/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(81/g 6/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(81/g 6/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(81/g 6/8))
    apply ratio_clear hq 10 <;> norm_num <;> linarith

/-- W entry: the cascade from 9/g1 fixes. -/
theorem ysw_fixes_V1 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h1 : 7*g 5 < 17*g 1) (hw : YSW g) :
    CascadeFixes (readings g) (9/g 1/8) := by
  have hw0 := hw
  obtain ⟨w1, w2, w5, a1, a2, e1⟩ := hw0
  have hp0 := hp
  rcases hp0 with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases a6 : 79*g 1 < 9*g 6 ∧ 9*g 6 < 81*g 1
  · by_cases a4 : (15*g 1 < 9*g 4 ∧ 9*g 4 < 17*g 1) ∧ 81*g 4 < 17*g 6
    · exact fixes_after_one_move
        (parent_step_eq_of_move (R := 9/g 1) (T := 17/g 4)
          (ys_V1_move_17 hp hE h1 a4.1.1 a4.1.2 (fun _ _ => a4.2.le)))
        (ysw_17_fixed hp hw a4.1.2.le a4.2.le)
    · have h4c : 15*g 1 < 9*g 4 → 9*g 4 < 17*g 1 → 17*g 6 ≤ 81*g 4 := by
        intro x y
        by_contra hc
        exact a4 ⟨⟨x, y⟩, lt_of_not_ge hc⟩
      have h17 : 17*g 6 ≤ 81*g 4 := by
        by_cases w : 9*g 4 < 17*g 1
        · exact h4c (by linarith) w
        · have w' : 17*g 1 ≤ 9*g 4 := le_of_not_gt w
          linarith [a6.2]
      exact fixes_after_one_move
        (parent_step_eq_of_move (R := 9/g 1) (T := 81/g 6)
          (ys_V1_move_81 hp hE h1 a6.1 a6.2 h4c))
        (ysw_81_fixed hp hw a6.2.le h17)
  · by_cases a4 : 15*g 1 < 9*g 4 ∧ 9*g 4 < 17*g 1
    · have hm := ys_V1_move_17 hp hE h1 a4.1 a4.2
        (fun x y => (a6 ⟨x, y⟩).elim)
      by_cases b : 81*g 4 ≤ 17*g 6
      · exact fixes_after_one_move
          (parent_step_eq_of_move (R := 9/g 1) (T := 17/g 4) hm)
          (ysw_17_fixed hp hw a4.2.le b)
      · have b' : 17*g 6 < 81*g 4 := lt_of_not_ge b
        have fwd81 : 9*g 6 ≤ 81*g 1 := by linarith [a4.2]
        exact rn_fixes_of_step
          (parent_step_eq_of_move (R := 9/g 1) (T := 17/g 4) hm)
          (fixes_after_one_move
            (parent_step_eq_of_move (R := 17/g 4) (T := 81/g 6)
              (ysw_17_move hp hw a4.2.le b'))
            (ysw_81_fixed hp hw fwd81 b'.le))
    · exact fixes_after_zero_moves (ys_V1_fixed hp hE h1 a4 a6)

/-! ## X5 entry, G route -/

def YSXG (g : Fin 7 → ℝ) : Prop :=
  15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3 ∧
  39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4 ∧ 7*g 6 < 41*g 3 ∧ 17*g 5 < 23*g 4

/-- The G context is derived from the actual X5/G entry: E gives
17g5 < 153g4/7; F with G gives 17g5 < 697g4/31. -/
theorem ysxg_of {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (x1 : 15*g 3 < 9*g 5) (x2 : 9*g 5 < 17*g 3)
    (hG : 39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4 ∧ 7*g 6 < 41*g 3)
    (hA : AReached g) : YSXG g := by
  obtain ⟨q1, q2, q3⟩ := hG
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have k5 : 17*g 5 < 23*g 4 := by
    rcases hA with hEg | ⟨f1, f2, f3⟩
    · linarith
    · linarith
  exact ⟨x1, x2, q1, q2, q3, k5⟩

/-- X5/G, at 17/g4 reached forward: every reader clear. -/
theorem ysxg_17_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXG g)
    (h1 : 7*g 5 < 17*g 1) (fwd : 9*g 4 ≤ 17*g 1) :
    step (readings g) (17/g 4/8) = 17/g 4/8 := by
  obtain ⟨x1, x2, q1, q2, q3, k5⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 4 := by linarith
  apply parent_step_eq_of_clear (R := 17/g 4)
  intro i
  apply not_lt_of_ge
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(17/g 4/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(17/g 4/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(17/g 4/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(17/g 4/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(17/g 4/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(17/g 4/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(17/g 4/8))
    apply ratio_clear hq 9 <;> norm_num <;> linarith

/-- X5/G, at 81/g6 reached from the x6 window at 9/g1: every reader clear.
x5: 553g5 < 1343g1 < 153g6, so 81g5 < 22.41g6. -/
theorem ysxg_81_fixed {g : Fin 7 → ℝ} (hp : Root1Domain g) (hc : YSXG g)
    (h1 : 7*g 5 < 17*g 1) (a : 79*g 1 < 9*g 6) (fwd : 9*g 6 ≤ 81*g 1) :
    step (readings g) (81/g 6/8) = 81/g 6/8 := by
  obtain ⟨x1, x2, q1, q2, q3, k5⟩ := hc
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hq : (0:ℝ) < g 6 := by linarith
  apply parent_step_eq_of_clear (R := 81/g 6)
  intro i
  apply not_lt_of_ge
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (g 0*(81/g 6/8))
    apply ratio_clear hq 0 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 1*(81/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 2*(81/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 3*(81/g 6/8))
    apply ratio_clear hq 1 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 4*(81/g 6/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 5*(81/g 6/8))
    apply ratio_clear hq 2 <;> norm_num <;> linarith
  · change (1/8:ℝ) ≤ distInt (g 6*(81/g 6/8))
    apply ratio_clear hq 10 <;> norm_num <;> linarith

/-- X5 entry on the G route: the cascade from 9/g1 fixes. -/
theorem ysxg_fixes_V1 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h1 : 7*g 5 < 17*g 1) (hc : YSXG g) :
    CascadeFixes (readings g) (9/g 1/8) := by
  have hc0 := hc
  obtain ⟨x1, x2, q1, q2, q3, k5⟩ := hc0
  have hp0 := hp
  rcases hp0 with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases a6 : 79*g 1 < 9*g 6 ∧ 9*g 6 < 81*g 1
  · exact fixes_after_one_move
      (parent_step_eq_of_move (R := 9/g 1) (T := 81/g 6)
        (ys_V1_move_81 hp hE h1 a6.1 a6.2 (fun _ _ => by linarith)))
      (ysxg_81_fixed hp hc h1 a6.1 a6.2.le)
  · by_cases a4 : 15*g 1 < 9*g 4 ∧ 9*g 4 < 17*g 1
    · exact fixes_after_one_move
        (parent_step_eq_of_move (R := 9/g 1) (T := 17/g 4)
          (ys_V1_move_17 hp hE h1 a4.1 a4.2 (fun x y => (a6 ⟨x, y⟩).elim)))
        (ysxg_17_fixed hp hc h1 a4.2.le)
    · exact fixes_after_zero_moves (ys_V1_fixed hp hE h1 a4 a6)

#print axioms ysw_17_core
#print axioms ysw_17_x6_clear
#print axioms ysw_17_x6_phase
#print axioms ysw_17_fixed
#print axioms ysw_17_move
#print axioms ysw_81_fixed
#print axioms ysw_fixes_V1
#print axioms ysxg_of
#print axioms ysxg_17_fixed
#print axioms ysxg_81_fixed
#print axioms ysxg_fixes_V1

end N8Review.ClaudeRoot1YSlow1WG
