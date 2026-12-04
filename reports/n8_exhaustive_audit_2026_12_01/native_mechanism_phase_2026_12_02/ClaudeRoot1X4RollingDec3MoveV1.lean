import ClaudeRoot1X4RollingDec3PhaseV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

Phases at X4 = 17/g4 and the actual move when x1 freshly returns there.
Under X4Sel, an active x1 has 9g1 ≤ 7g2 ≤ 21 (`rx_x1_fresh`), so its opening
9/g1 is at least every other active opening:
  25/g5 (25g1 ≤ 175/3 < 63 ≤ 9g5), 81/g6 (81g1 ≤ 189 < 225 ≤ 9g6),
  89/g6 (89g1 ≤ 623/3 < 225 ≤ 9g6).
-/

namespace N8Review.ClaudeRoot1X4Move

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1RollingV2Select
open N8Review.ClaudeRoot1X4Phase

theorem rx_x1_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : X1W g) :
    InWay (g 1) (17/g 4/8) ∧ nextOpening (g 1) (17/g 4/8) = 9/g 1/8 := by
  obtain ⟨ha, hb⟩ := hw
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 1) (C := 17) (q := g 4)
    (by linarith : (0:ℝ)<g 4) 1 (by norm_num <;> linarith) (by norm_num <;> linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 1) (17/g 4/8) = (((1:ℤ):ℝ)+1/8)/g 1 := hh.2
       _ = 9/g 1/8 := by ring

theorem rx_x5_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : X5W g) :
    InWay (g 5) (17/g 4/8) ∧ nextOpening (g 5) (17/g 4/8) = 25/g 5/8 := by
  obtain ⟨ha, hb⟩ := hw
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 5) (C := 17) (q := g 4)
    (by linarith : (0:ℝ)<g 4) 3 (by norm_num <;> linarith) (by norm_num <;> linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 5) (17/g 4/8) = (((3:ℤ):ℝ)+1/8)/g 5 := hh.2
       _ = 25/g 5/8 := by ring

theorem rx_x6a_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : X6Wa g) :
    InWay (g 6) (17/g 4/8) ∧ nextOpening (g 6) (17/g 4/8) = 81/g 6/8 := by
  obtain ⟨ha, hb⟩ := hw
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 6) (C := 17) (q := g 4)
    (by linarith : (0:ℝ)<g 4) 10 (by norm_num <;> linarith) (by norm_num <;> linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 6) (17/g 4/8) = (((10:ℤ):ℝ)+1/8)/g 6 := hh.2
       _ = 81/g 6/8 := by ring

theorem rx_x6b_phase {g : Fin 7 → ℝ} (hp : Root1Domain g) (hw : X6Wb g) :
    InWay (g 6) (17/g 4/8) ∧ nextOpening (g 6) (17/g 4/8) = 89/g 6/8 := by
  obtain ⟨ha, hb⟩ := hw
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hh := ratio_phase (d := g 6) (C := 17) (q := g 4)
    (by linarith : (0:ℝ)<g 4) 11 (by norm_num <;> linarith) (by norm_num <;> linarith)
  refine ⟨hh.1, ?_⟩
  calc nextOpening (g 6) (17/g 4/8) = (((11:ℤ):ℝ)+1/8)/g 6 := hh.2
       _ = 89/g 6/8 := by ring

theorem rx_x5_band {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hw : InWay (g 5) (17/g 4/8)) : X5W g := by
  by_contra hn
  exact (not_lt_of_ge (rx_x5_clear hp hn)) hw

theorem rx_x6_band {g : Fin 7 → ℝ} (hp : Root1Domain g) (hb4 : B4 g)
    (hw : InWay (g 6) (17/g 4/8)) : X6Wa g ∨ X6Wb g := by
  by_contra hn
  exact (not_lt_of_ge (rx_x6_clear hp hb4 (fun h => hn (Or.inl h))
    (fun h => hn (Or.inr h)))) hw

/-- A fresh x1 return at X4 is the actual latest opening: X4 -> 9/g1. -/
theorem rx_X4_move_to_x1 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (h2 : 7*g 5 < 17*g 2) (hs : X4Sel g) (hw : X1W g) :
    IsMove (readings g) (17/g 4/8) (9/g 1/8) := by
  have hb4 : B4 g := hs.1
  have h3x := rx_x3_face hp hE h2 hb4
  have hf := rx_x1_fresh hp hs hw
  have h1p := rx_x1_phase hp hw
  apply parent_move_of_latest_candidate (R := 17/g 4) (T := 9/g 1) 1 h1p.1 ?_ h1p.2
  intro d hd hwd
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hwd ⊢
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  by_cases hi1 : i = 1
  · subst i; rw [h1p.2]
  · by_cases hi5 : i = 5
    · subst i
      rw [(rx_x5_phase hp (rx_x5_band hp hwd)).2]
      have hcomp : 25/g 5 ≤ 9/g 1 := by
        rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 5) (by linarith : (0:ℝ)<g 1)]
        linarith
      exact div_le_div_of_nonneg_right hcomp (by norm_num)
    · by_cases hi6 : i = 6
      · subst i
        rcases rx_x6_band hp hb4 hwd with ha | hb'
        · rw [(rx_x6a_phase hp ha).2]
          have hcomp : 81/g 6 ≤ 9/g 1 := by
            rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 1)]
            linarith
          exact div_le_div_of_nonneg_right hcomp (by norm_num)
        · rw [(rx_x6b_phase hp hb').2]
          have hcomp : 89/g 6 ≤ 9/g 1 := by
            rw [div_le_div_iff₀ (by linarith : (0:ℝ)<g 6) (by linarith : (0:ℝ)<g 1)]
            linarith
          exact div_le_div_of_nonneg_right hcomp (by norm_num)
      · exact ((not_lt_of_ge (rx_X4_clear_core hp hb4 h3x i hi1 hi5 hi6)) hwd).elim

#print axioms rx_x1_phase
#print axioms rx_x5_phase
#print axioms rx_x6a_phase
#print axioms rx_x6b_phase
#print axioms rx_x5_band
#print axioms rx_x6_band
#print axioms rx_X4_move_to_x1

end N8Review.ClaudeRoot1X4Move
