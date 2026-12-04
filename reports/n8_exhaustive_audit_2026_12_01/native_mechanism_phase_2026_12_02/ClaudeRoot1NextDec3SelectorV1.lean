import ClaudeRoot1Dec3ResidualStepV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03). NOT compiled here; root owns the compiler.

Object: the actual native `step` at X = 9/g3 on Root1Domain, when X is blocked
(`¬ XClear`). Active candidates only:
  x5 on lap 2 (band 15g3 < 9g5 < 17g3)  -> Y = 17/g5
  x6 on lap 6 (band 47g3 < 9g6 < 49g3)  -> Z = 49/g6
  x6 on lap 7 (band 55g3 < 9g6 < 57g3)  -> W = 57/g6
x0..x4 are clear at X on all Root1 (accepted `r1_X_clear_core`). The two x6
bands are disjoint. Y > Z always on Root1 (49*g5 ≤ 392 < 425 ≤ 17*g6); Y vs W
is the comparison 17*g6 vs 57*g5; at the tie both values coincide.

Also: `rn_fixes_of_step` (prepend one actual step to a fixed cascade) and
`rn_prefix_to_X` (the accepted S→E(→F)→A(→G)→X steps under `ReachesX`), so any
fixed continuation from X yields `CascadeFixes` from 1/8.
-/

namespace N8Review.ClaudeRoot1NextSelector

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1Dec3ResidualStep

def X5Band (g : Fin 7 → ℝ) : Prop := 15*g 3 < 9*g 5 ∧ 9*g 5 < 17*g 3
def ZBand (g : Fin 7 → ℝ) : Prop := 47*g 3 < 9*g 6 ∧ 9*g 6 < 49*g 3
def WBand (g : Fin 7 → ℝ) : Prop := 55*g 3 < 9*g 6 ∧ 9*g 6 < 57*g 3

/-! ## Prepending one actual step -/

def rnShift (t0 : ℝ) (seq : ℕ → ℝ) : ℕ → ℝ
  | 0 => t0
  | k+1 => seq k

theorem rn_fixes_of_step {ds : Finset ℝ} {t0 t1 : ℝ}
    (h : step ds t0 = t1) (hf : CascadeFixes ds t1) : CascadeFixes ds t0 := by
  obtain ⟨seq, hs0, hmv, N, hN⟩ := hf
  refine ⟨rnShift t0 seq, rfl, ?_, N+1, ?_⟩
  · intro n
    cases n with
    | zero =>
      show IsMove ds t0 (seq 0)
      rw [hs0, ← h]
      exact isMove_step ds t0
    | succ k =>
      show IsMove ds (seq k) (seq (k+1))
      exact hmv k
  · show seq (N+1) = seq N
    exact hN

/-! ## x6 phases at X -/

theorem rn_X_Z_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hz : ZBand g) :
    InWay (g 6) (9/g 3/8) ∧ nextOpening (g 6) (9/g 3/8) = 49/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 6) (C := 9) (q := g 3)
    (by linarith : (0:ℝ)<g 3) 6 (by norm_num; linarith [hz.1]) (by norm_num; linarith [hz.2])
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 6) (9/g 3/8) = (((6:ℤ):ℝ)+1/8)/g 6 := h.2
       _ = 49/g 6/8 := by ring

theorem rn_X_W_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hz : WBand g) :
    InWay (g 6) (9/g 3/8) ∧ nextOpening (g 6) (9/g 3/8) = 57/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h := ratio_phase (d := g 6) (C := 9) (q := g 3)
    (by linarith : (0:ℝ)<g 3) 7 (by norm_num; linarith [hz.1]) (by norm_num; linarith [hz.2])
  refine ⟨h.1, ?_⟩
  calc nextOpening (g 6) (9/g 3/8) = (((7:ℤ):ℝ)+1/8)/g 6 := h.2
       _ = 57/g 6/8 := by ring

theorem rn_X_x5_band_of_way {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hw : InWay (g 5) (9/g 3/8)) : X5Band g := by
  by_contra hn
  exact (not_lt_of_ge (r1_X_x5_clear hp hn)) hw

theorem rn_X_x6_band_of_way {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hw : InWay (g 6) (9/g 3/8)) : ZBand g ∨ WBand g := by
  by_contra hn
  have h1 : ¬ ZBand g := fun h => hn (Or.inl h)
  have h2 : ¬ WBand g := fun h => hn (Or.inr h)
  exact (not_lt_of_ge (r1_X_x6_clear hp h1 h2)) hw

/-! ## The three actual moves out of X -/

theorem rn_X_move_to_Y {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h5 : X5Band g) (hW : WBand g → 57*g 5 ≤ 17*g 6) :
    IsMove (readings g) (9/g 3/8) (17/g 5/8) := by
  have h5p := r1_X_x5_phase hp h5
  apply parent_move_of_latest_candidate (R := 9/g 3) (T := 17/g 5) 5 h5p.1 ?_ h5p.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases hi5 : i = 5
  · subst i; rw [h5p.2]
  · by_cases hi6 : i = 6
    · subst i
      rcases rn_X_x6_band_of_way hp hw with hZ | hWb
      · rw [(rn_X_Z_phase hp hZ).2]
        have hcomp : 49/g 6 ≤ 17/g 5 := by
          rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 5)]
          linarith
        exact div_le_div_of_nonneg_right hcomp (by norm_num)
      · rw [(rn_X_W_phase hp hWb).2]
        have hc := hW hWb
        have hcomp : 57/g 6 ≤ 17/g 5 := by
          rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 5)]
          linarith
        exact div_le_div_of_nonneg_right hcomp (by norm_num)
    · exact ((not_lt_of_ge (r1_X_clear_core hp i hi5 hi6)) hw).elim

theorem rn_X_move_to_Z {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hZ : ZBand g) (h5 : ¬ X5Band g) :
    IsMove (readings g) (9/g 3/8) (49/g 6/8) := by
  have hz := rn_X_Z_phase hp hZ
  apply parent_move_of_unique_blocker (R := 9/g 3) (T := 49/g 6) 6 hz.1 ?_ hz.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  by_cases hi6 : i = 6
  · subst i; exact hi.symm
  · rw [← hi] at hw
    by_cases hi5 : i = 5
    · subst i; exact ((not_lt_of_ge (r1_X_x5_clear hp h5)) hw).elim
    · exact ((not_lt_of_ge (r1_X_clear_core hp i hi5 hi6)) hw).elim

theorem rn_X_move_to_W {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hWb : WBand g) (h5 : X5Band g → 17*g 6 ≤ 57*g 5) :
    IsMove (readings g) (9/g 3/8) (57/g 6/8) := by
  have hw6 := rn_X_W_phase hp hWb
  apply parent_move_of_latest_candidate (R := 9/g 3) (T := 57/g 6) 6 hw6.1 ?_ hw6.2
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw ⊢
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases hi6 : i = 6
  · subst i; rw [hw6.2]
  · by_cases hi5 : i = 5
    · subst i
      have hband := rn_X_x5_band_of_way hp hw
      rw [(r1_X_x5_phase hp hband).2]
      have hc := h5 hband
      have hcomp : 17/g 5 ≤ 57/g 6 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 5) (by linarith : (0:ℝ)<g 6)]
        linarith
      exact div_le_div_of_nonneg_right hcomp (by norm_num)
    · exact ((not_lt_of_ge (r1_X_clear_core hp i hi5 hi6)) hw).elim

/-- Complete selector at a blocked X, active candidates only. The tie
17*g6 = 57*g5 is assigned to the Y disjunct (17/g5 = 57/g6 there). -/
theorem rn_X_selector {g : Fin 7 → ℝ} (hp : Root1Domain g) (hnX : ¬ XClear g) :
    (X5Band g ∧ (WBand g → 57*g 5 ≤ 17*g 6) ∧
      step (readings g) (9/g 3/8) = 17/g 5/8) ∨
    (¬ X5Band g ∧ ZBand g ∧ step (readings g) (9/g 3/8) = 49/g 6/8) ∨
    (WBand g ∧ (X5Band g → 17*g 6 ≤ 57*g 5) ∧
      step (readings g) (9/g 3/8) = 57/g 6/8) := by
  by_cases h5 : X5Band g
  · by_cases hWc : WBand g ∧ 17*g 6 < 57*g 5
    · right; right
      exact ⟨hWc.1, fun _ => hWc.2.le,
        parent_step_eq_of_move (R := 9/g 3) (T := 57/g 6)
          (rn_X_move_to_W hp hWc.1 (fun _ => hWc.2.le))⟩
    · left
      have hW : WBand g → 57*g 5 ≤ 17*g 6 := fun hw => by
        by_contra hlt
        exact hWc ⟨hw, lt_of_not_ge hlt⟩
      exact ⟨h5, hW, parent_step_eq_of_move (R := 9/g 3) (T := 17/g 5)
        (rn_X_move_to_Y hp h5 hW)⟩
  · have hZW : ZBand g ∨ WBand g := by
      by_contra hn
      apply hnX
      exact ⟨h5, fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
    rcases hZW with hZ | hWb
    · right; left
      exact ⟨h5, hZ, parent_step_eq_of_move (R := 9/g 3) (T := 49/g 6)
        (rn_X_move_to_Z hp hZ h5)⟩
    · right; right
      exact ⟨hWb, fun h => (h5 h).elim,
        parent_step_eq_of_move (R := 9/g 3) (T := 57/g 6)
          (rn_X_move_to_W hp hWb (fun h => (h5 h).elim))⟩

/-! ## Entry from the accepted family: the actual prefix to X -/

theorem rn_prefix_to_X {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hf : CascadeFixes (readings g) (9/g 3/8)) :
    CascadeFixes (readings g) (1/8) := by
  obtain ⟨hgt, hAR, hroute⟩ := hR
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have h34 : g 3 ≤ g 4 := by linarith
  have fromA : CascadeFixes (readings g) (9/g 4/8) := by
    by_cases hx3 : 7*g 4 < 9*g 3 ∧ g 3 < g 4
    · exact rn_fixes_of_step (parent_step_eq_of_move (R := 9/g 4) (T := 9/g 3)
        (r1_A_move_to_X hp hx3.1 hx3.2)) hf
    · have hc := r1_x3_clear_case h34 hx3
      rcases hroute with h1 | ⟨htA1, htA2, hx3G⟩
      · exact (hx3 h1).elim
      · have htopA : 39*g 4 < 9*g 6 ∧ 9*g 6 < 41*g 4 := ⟨htA1, htA2⟩
        exact rn_fixes_of_step (parent_step_eq_of_move (R := 9/g 4) (T := 41/g 6)
            (r1_A_move_to_G hp hc htopA))
          (rn_fixes_of_step (parent_step_eq_of_move (R := 41/g 6) (T := 9/g 3)
            (r1_G_move_to_X hp htopA.2.le hx3G)) hf)
  have fromE : CascadeFixes (readings g) (9/g 5/8) := by
    by_cases h4clear : 9*g 4 ≤ 7*g 5
    · rcases hAR with hlt | ⟨hE1, hE2, hFA⟩
      · exact absurd hlt (not_lt_of_ge h4clear)
      · have htopE : 31*g 5 < 9*g 6 ∧ 9*g 6 < 33*g 5 := ⟨hE1, hE2⟩
        exact rn_fixes_of_step (parent_step_eq_of_move (R := 9/g 5) (T := 33/g 6)
            (r1_E_move_to_F hp h4clear htopE))
          (rn_fixes_of_step (parent_step_eq_of_move (R := 33/g 6) (T := 9/g 4)
            (r1_F_move_to_A hp hE2 hFA)) fromA)
    · exact rn_fixes_of_step (parent_step_eq_of_move (R := 9/g 5) (T := 9/g 4)
        (r1_E_move_to_A hp (lt_of_not_ge h4clear))) fromA
  exact rn_fixes_of_step (r1_start_step_to_E hp hgt) fromE

#print axioms rn_fixes_of_step
#print axioms rn_X_Z_phase
#print axioms rn_X_W_phase
#print axioms rn_X_x5_band_of_way
#print axioms rn_X_x6_band_of_way
#print axioms rn_X_move_to_Y
#print axioms rn_X_move_to_Z
#print axioms rn_X_move_to_W
#print axioms rn_X_selector
#print axioms rn_prefix_to_X

end N8Review.ClaudeRoot1NextSelector
