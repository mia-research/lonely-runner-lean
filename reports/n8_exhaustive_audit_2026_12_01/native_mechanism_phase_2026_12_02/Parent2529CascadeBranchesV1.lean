import Fresh.Cascade
import Fresh.Localisation
import Parent2529CascadeV3
import Parent2529TerminalV1

/-! Report-only branch adapters for the exact saved parent. The root
owns compilation. This imports the checked parent core and terminal-G
piece, and adds no global cascade machinery. -/

namespace N8Review.Parent2529CascadeBranchesV1

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529Terminal

def E (g : Fin 7 → ℝ) : ℝ := 9 / g 5
def F (g : Fin 7 → ℝ) : ℝ := 33 / g 6
def A (g : Fin 7 → ℝ) : ℝ := 9 / g 4
def H (g : Fin 7 → ℝ) : ℝ := 9 / g 4
def G (g : Fin 7 → ℝ) : ℝ := 41 / g 6

/-- A convenient scaled product form for applying the existing
closed-window clearance lemma at physical time R/8. -/
theorem clear_of_scaled_product {d R : ℝ} {z : ℤ}
    (hlo : 8 * (z : ℝ) + 1 ≤ d * R)
    (hhi : d * R ≤ 8 * (z : ℝ) + 7) :
    (1/8 : ℝ) ≤ distInt (d * (R/8)) := by
  apply clear_of_scaled_gap (d := d) (R := R) (z := z)
  · have he : d * (R/8) = d * R/8 := by ring
    rw [he, le_div_iff₀ (by norm_num : (0:ℝ)<8)]
    nlinarith
  · have he : d * (R/8) = d * R/8 := by ring
    rw [he, div_le_iff₀ (by norm_num : (0:ℝ)<8)]
    nlinarith

/-- In the actual source time, the lower x4 reading opens at A. -/
theorem x4_opening_at_E {g : Fin 7 → ℝ} (hp : Parent g)
    (hblock : 7 * g 5 < 9 * g 4) :
    nextOpening (g 4) (E g / 8) = A g / 8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h5pos : (0:ℝ)<g 5 := by linarith
  have hphase : |g 4 * (E g/8) - (1:ℝ)| < 1/8 := by
    rw [abs_lt]
    constructor
    · have he : g 4 * (E g/8) = 9*g 4/(8*g 5) := by
        dsimp [E]; field_simp
      rw [he]
      rw [lt_div_iff₀ (by positivity : (0:ℝ)<8*g 5)]
      norm_num
      nlinarith [hblock]
    · have he : g 4 * (E g/8) = 9*g 4/(8*g 5) := by
        dsimp [E]; field_simp
      rw [he]
      rw [div_lt_iff₀ (by positivity : (0:ℝ)<8*g 5)]
      norm_num
      nlinarith [h4u,h5l]
  rw [nextOpening_scaled_lap hphase]
  dsimp [A]
  norm_num
  field_simp

/-- At E, a top reading in its open zone around lap 4 opens at F. -/
theorem top_opening_at_E {g : Fin 7 → ℝ} (hp : Parent g)
    (hblock : 31 * g 5 < 9 * g 6) (hupper : 9 * g 6 < 33 * g 5) :
    nextOpening (g 6) (E g/8) = F g/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h5pos : (0:ℝ)<g 5 := by linarith
  have hphase : |g 6 * (E g/8) - (4:ℝ)| < 1/8 := by
    rw [abs_lt]
    constructor
    · have he : g 6 * (E g/8) = 9*g 6/(8*g 5) := by dsimp [E]; field_simp
      rw [he, lt_div_iff₀ (by positivity : (0:ℝ)<8*g 5)]
      norm_num
      nlinarith [hblock]
    · have he : g 6 * (E g/8) = 9*g 6/(8*g 5) := by dsimp [E]; field_simp
      rw [he, div_lt_iff₀ (by positivity : (0:ℝ)<8*g 5)]
      norm_num
      nlinarith [hupper]
  rw [nextOpening_scaled_lap hphase]
  dsimp [F]
  norm_num
  field_simp

/-- At the later x4 handover, the top reader's open zone around lap 5
has the source opening G. -/
theorem top_opening_at_x4_landing {g : Fin 7 → ℝ} (hp : Parent g)
    {R : ℝ} (hR : R = A g ∨ R = H g)
    (hblock : 39 * g 4 < 9 * g 6)
    (hupper : 9 * g 6 < 41 * g 4) :
    nextOpening (g 6) (R/8) = G g/8 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  rcases hR with rfl | rfl
  · have hphase : |g 6 * (A g/8) - (5:ℝ)| < 1/8 := by
      rw [abs_lt]
      constructor
      · have he : g 6 * (A g/8) = 9*g 6/(8*g 4) := by dsimp [A]; field_simp
        rw [he, lt_div_iff₀ (by positivity : (0:ℝ)<8*g 4)]
        norm_num
        nlinarith [hblock]
      · have he : g 6 * (A g/8) = 9*g 6/(8*g 4) := by dsimp [A]; field_simp
        rw [he, div_lt_iff₀ (by positivity : (0:ℝ)<8*g 4)]
        norm_num
        nlinarith [hupper]
    rw [nextOpening_scaled_lap hphase]
    dsimp [G]
    norm_num
    field_simp
  · have hphase : |g 6 * (H g/8) - (5:ℝ)| < 1/8 := by
      rw [abs_lt]
      constructor
      · have he : g 6 * (H g/8) = 9*g 6/(8*g 4) := by dsimp [H]; field_simp
        rw [he, lt_div_iff₀ (by positivity : (0:ℝ)<8*g 4)]
        norm_num
        nlinarith [hblock]
      · have he : g 6 * (H g/8) = 9*g 6/(8*g 4) := by dsimp [H]; field_simp
        rw [he, div_lt_iff₀ (by positivity : (0:ℝ)<8*g 4)]
        norm_num
        nlinarith [hupper]
    rw [nextOpening_scaled_lap hphase]
    dsimp [G]
    norm_num
    field_simp

/-- If the exact branch phases and comparison identify A as the latest
blocked opening at E, this is the native IsMove witness. The universal
phase/max premises are the remaining arithmetic input to discharge from
Parent in the eventual adapter. -/
theorem E_to_A_isMove {g : Fin 7 → ℝ} (hp : Parent g)
    (h4way : InWay (g 4) (E g/8))
    (hmax : ∀ d ∈ readings g, InWay d (E g/8) →
      nextOpening d (E g/8) ≤ A g/8)
    (h4zone : 7*g 5 < 9*g 4) :
    IsMove (readings g) (E g/8) (A g/8) := by
  apply parent_move_of_latest_candidate (g:=g) (R:=E g) (T:=A g) 4
    h4way hmax
  exact x4_opening_at_E hp h4zone

/-- The top-only E branch is an actual native step to F. -/
theorem E_to_F_isMove {g : Fin 7 → ℝ} (hp : Parent g)
    (h6way : InWay (g 6) (E g/8))
    (hmax : ∀ d ∈ readings g, InWay d (E g/8) →
      nextOpening d (E g/8) ≤ F g/8)
    (hzone : 31*g 5 < 9*g 6) (hupper : 9*g 6 < 33*g 5) :
    IsMove (readings g) (E g/8) (F g/8) := by
  apply parent_move_of_latest_candidate (g:=g) (R:=E g) (T:=F g) 6
    h6way hmax
  exact top_opening_at_E hp hzone hupper

/-- The later x4 handover at F is an actual native step to H. -/
theorem F_to_H_isMove {g : Fin 7 → ℝ} (hp : Parent g)
    (h4way : InWay (g 4) (F g/8))
    (hmax : ∀ d ∈ readings g, InWay d (F g/8) →
      nextOpening d (F g/8) ≤ H g/8)
    (hzone : 7*g 6 < 33*g 4) :
    IsMove (readings g) (F g/8) (H g/8) := by
  apply parent_move_of_latest_candidate (g:=g) (R:=F g) (T:=H g) 4
    h4way hmax
  have h4pos : (0:ℝ)<g 4 := by
    rcases hp with ⟨_,_,_,_,_,_,_,h4l,_,_,_,_,_,_⟩; linarith
  have hphase : |g 4 * (F g/8) - (1:ℝ)| < 1/8 := by
    rw [abs_lt]
    constructor
    · have he : g 4 * (F g/8) = 33*g 4/(8*g 6) := by dsimp [F]; field_simp
      rw [he, lt_div_iff₀ (by positivity : (0:ℝ)<8*g 6)]
      norm_num
      nlinarith [hzone]
    · have he : g 4 * (F g/8) = 33*g 4/(8*g 6) := by dsimp [F]; field_simp
      rw [he, div_lt_iff₀ (by positivity : (0:ℝ)<8*g 6)]
      norm_num
      rcases hp with ⟨_,_,_,_,_,_,_,_,h4u,_,_,h6l,_,_⟩
      nlinarith [h4u,h6l]
  exact nextOpening_scaled_lap hphase

/-- A top blocker at A or H is connected to the accepted terminal-G
clearance theorem by its real incoming guard. -/
theorem top_handover_reaches_terminal {g : Fin 7 → ℝ} (hp : Parent g)
    {R : ℝ} (hR : R = A g ∨ R = H g)
    (hway : InWay (g 6) (R/8))
    (hmax : ∀ d ∈ readings g, InWay d (R/8) →
      nextOpening d (R/8) ≤ G g/8)
    (hzoneLo : 39*g 4 < 9*g 6)
    (hguard : 9*g 6 ≤ 41*g 4) :
    step (readings g) (R/8) = G g/8 ∧
      step (readings g) (G g/8) = G g/8 := by
  have hopen := top_opening_at_x4_landing hp hR hzoneLo (by nlinarith [hguard])
  have hm := parent_move_of_latest_candidate (g:=g) (R:=R) (T:=G g) 6
    hway hmax hopen
  constructor
  · exact parent_step_eq_of_move hm
  · exact terminal_step_fixed hp hguard

/-- Phase-window terminal points are actual fixed cascade steps. This
adapter leaves each branch's per-coordinate phase proof explicit. -/
theorem parent_clear_windows_fix_step {g : Fin 7 → ℝ} {R : ℝ}
    (hwin : ∀ i : Fin 7, ∃ z : ℤ,
      (z:ℝ)+1/8 ≤ g i*(R/8) ∧ g i*(R/8) ≤ (z:ℝ)+7/8) :
    step (readings g) (R/8) = R/8 := by
  apply parent_step_eq_of_clear
  intro i hi
  obtain ⟨z,hlo,hhi⟩ := hwin i
  exact not_inWay_iff.mpr (clear_of_scaled_gap hlo hhi)

#print axioms clear_of_scaled_product
#print axioms x4_opening_at_E
#print axioms top_opening_at_E
#print axioms top_opening_at_x4_landing
#print axioms E_to_A_isMove
#print axioms E_to_F_isMove
#print axioms F_to_H_isMove
#print axioms top_handover_reaches_terminal
#print axioms parent_clear_windows_fix_step

end N8Review.Parent2529CascadeBranchesV1
