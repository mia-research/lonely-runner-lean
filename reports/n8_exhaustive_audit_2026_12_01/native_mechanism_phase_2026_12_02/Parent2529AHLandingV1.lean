import Fresh.Cascade
import Fresh.Localisation
import Parent2529CascadeV3
import Parent2529TerminalV1

/-! The shared A/H handover, proved from the parent phase bounds. This
is a report-only Lean draft; root owns compiler validation. -/

namespace N8Review.Parent2529AHLanding
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529Terminal

/-- At either x4 landing, every non-top reading lies in a closed clear
window. The guard `36≤7*x4` is paid by both incoming branches. -/
theorem x4_landing_clear_except_top {g : Fin 7 → ℝ} (hp : Parent g)
    (h36 : 36 ≤ 7*g 4) :
    ∀ i : Fin 7, i ≠ 6 →
      (1/8 : ℝ) ≤ distInt (g i * (9/g 4/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h4pos : (0:ℝ)<g 4 := by linarith
  intro i hne
  have he : g i * (9/g 4/8) = 9*g i/(8*g 4) := by field_simp
  rw [he]
  have hden : (0:ℝ)<8*g 4 := by positivity
  fin_cases i
  · change (1/8:ℝ) ≤ distInt (9*g 0/(8*g 4))
    apply clear_of_window (0 : ℤ)
    · rw [le_div_iff₀ hden]; norm_num; nlinarith [h0,h4u]
    · rw [div_le_iff₀ hden]; norm_num; nlinarith [h4l]
  · change (1/8:ℝ) ≤ distInt (9*g 1/(8*g 4))
    apply clear_of_window (0 : ℤ)
    · rw [le_div_iff₀ hden]; norm_num; nlinarith [h1l,h4u]
    · rw [div_le_iff₀ hden]; norm_num; nlinarith [h1u,h4l]
  · change (1/8:ℝ) ≤ distInt (9*g 2/(8*g 4))
    apply clear_of_window (0 : ℤ)
    · rw [le_div_iff₀ hden]; norm_num; nlinarith [h2l,h4u]
    · rw [div_le_iff₀ hden]; norm_num; nlinarith [h2u,h4l]
  · change (1/8:ℝ) ≤ distInt (9*g 3/(8*g 4))
    apply clear_of_window (0 : ℤ)
    · rw [le_div_iff₀ hden]; norm_num; nlinarith [h3l,h4u]
    · rw [div_le_iff₀ hden]; norm_num; nlinarith [h3u,h36]
  · change (1/8:ℝ) ≤ distInt (9*g 4/(8*g 4))
    apply clear_of_window (1 : ℤ) <;> field_simp <;> norm_num
  · change (1/8:ℝ) ≤ distInt (9*g 5/(8*g 4))
    apply clear_of_window (1 : ℤ)
    · rw [le_div_iff₀ hden]; norm_num; nlinarith [h5l,h4u]
    · rw [div_le_iff₀ hden]; norm_num; nlinarith [h5u,h36]
  · exact (hne rfl).elim

/-- On this shared landing the top reader's strict lap-5 phase forces
its actual source next opening at G. -/
theorem top_opening_at_x4_landing {g : Fin 7 → ℝ} (hp : Parent g)
    (h36 : 36 ≤ 7*g 4)
    (hlo : 39*g 4 < 9*g 6) (hhi : 9*g 6 < 41*g 4) :
    nextOpening (g 6) (9/g 4/8) = 41/g 6/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h4pos : (0:ℝ)<g 4 := by linarith
  have hphase : |g 6*(9/g 4/8) - (5:ℝ)| < 1/8 := by
    have he : g 6*(9/g 4/8) = 9*g 6/(8*g 4) := by field_simp
    rw [he, abs_lt]
    constructor
    · rw [lt_div_iff₀ (by positivity : (0:ℝ)<8*g 4)]
      norm_num
      nlinarith [hlo]
    · rw [div_lt_iff₀ (by positivity : (0:ℝ)<8*g 4)]
      norm_num
      nlinarith [hhi]
  rw [nextOpening_scaled_lap hphase]
  norm_num
  field_simp

/-- Actual native handover at A or H: the exact top-zone phase is the
only blocker, and its unique opening is G. -/
theorem x4_landing_top_move {g : Fin 7 → ℝ} (hp : Parent g)
    (h36 : 36 ≤ 7*g 4)
    (hlo : 39*g 4 < 9*g 6) (hhi : 9*g 6 < 41*g 4) :
    IsMove (readings g) (9/g 4/8) (41/g 6/8) := by
  have hway : InWay (g 6) (9/g 4/8) := by
    have hphase : |g 6*(9/g 4/8) - (5:ℝ)| < 1/8 := by
      have he : g 6*(9/g 4/8) = 9*g 6/(8*g 4) := by field_simp
      rw [he, abs_lt]
      constructor
      · rw [lt_div_iff₀ (by positivity : (0:ℝ)<8*g 4)]
        norm_num
        nlinarith [hlo]
      · rw [div_lt_iff₀ (by positivity : (0:ℝ)<8*g 4)]
        norm_num
        nlinarith [hhi]
    exact inWay_of_scaled_zone (d:=g 6) (R:=9/g 4) (z:=5)
      (by have := abs_lt.mp hphase; linarith)
      (by have := abs_lt.mp hphase; linarith)
  have hopen := top_opening_at_x4_landing hp h36 hlo hhi
  have hunique : ∀ d ∈ readings g, InWay d (9/g 4/8) → d = g 6 := by
    intro d hd hw
    obtain ⟨i, hi⟩ := reading_index_of_mem hd
    by_cases hik : i = 6
    · subst i; exact hi.symm
    · have hc := x4_landing_clear_except_top hp h36 i hik
      rw [← hi] at hw
      exact (not_lt_of_ge hc) hw
  exact parent_move_of_unique_blocker (g:=g) (R:=9/g 4) (T:=41/g 6)
    6 hway hunique hopen

/-- The handover is the actual deterministic step and the next step
fixes at G by the existing terminal theorem. -/
theorem x4_landing_step_and_terminal {g : Fin 7 → ℝ} (hp : Parent g)
    (h36 : 36 ≤ 7*g 4)
    (hlo : 39*g 4 < 9*g 6) (hhi : 9*g 6 < 41*g 4) :
    step (readings g) (9/g 4/8) = 41/g 6/8 ∧
      step (readings g) (41/g 6/8) = 41/g 6/8 := by
  have hm := x4_landing_top_move hp h36 hlo hhi
  constructor
  · exact parent_step_eq_of_move hm
  · exact terminal_step_fixed hp (by nlinarith [hhi])

#print axioms x4_landing_clear_except_top
#print axioms top_opening_at_x4_landing
#print axioms x4_landing_top_move
#print axioms x4_landing_step_and_terminal

end N8Review.Parent2529AHLanding
