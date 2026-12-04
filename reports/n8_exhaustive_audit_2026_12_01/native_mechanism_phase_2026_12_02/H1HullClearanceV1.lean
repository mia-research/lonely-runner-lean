import Fresh.Localisation

/-! Applications of the existing closed-gap clearance theorem to the
two recorded h1 endpoints. Exact saved hull only; no universal reduction,
actual-prefix theorem, or first-landing assertion is made here. -/
namespace N8Review.H1Hull
open Fresh Fresh.Localisation

def Hull (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  99/32 ≤ g 1 ∧ g 1 ≤ 201/64 ∧
  237/64 ≤ g 2 ∧ g 2 ≤ 15/4 ∧
  67/16 ≤ g 3 ∧ g 3 ≤ 17/4 ∧
  167/32 ≤ g 4 ∧ g 4 ≤ 21/4 ∧
  7 ≤ g 5 ∧ g 5 ≤ 225/32 ∧
  2339/64 ≤ g 6 ∧ g 6 ≤ 1175/32

def positiveLap : Fin 7 → ℤ := ![0,0,0,0,0,1,6]
def negativeLap : Fin 7 → ℤ := ![0,1,1,1,2,2,14]

theorem positive_endpoint_clear {g : Fin 7 → ℝ} (h : Hull g)
    (hside : 7*g 4 ≤ g 6) :
    ∀ i, (1/8 : ℝ) ≤ distInt (g i * (49/g 6/8)) := by
  rcases h with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  have hp : (0 : ℝ) < g 6 := by linarith
  intro i
  have hl : (positiveLap i : ℝ)+1/8 ≤ 49*g i/(8*g 6) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8*g 6)]
    fin_cases i <;> norm_num [positiveLap] <;> nlinarith
  have hu : 49*g i/(8*g 6) ≤ (positiveLap i : ℝ)+7/8 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8*g 6)]
    fin_cases i <;> norm_num [positiveLap] <;> nlinarith
  have he : g i * (49/g 6/8) = 49*g i/(8*g 6) := by field_simp; ring
  rw [he]
  exact clear_of_window (positiveLap i) hl hu

theorem negative_endpoint_clear {g : Fin 7 → ℝ} (h : Hull g)
    (hside : g 6 ≤ 7*g 4) :
    ∀ i, (1/8 : ℝ) ≤ distInt (g i * (17/g 4/8)) := by
  rcases h with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  have hp : (0 : ℝ) < g 4 := by linarith
  intro i
  have hl : (negativeLap i : ℝ)+1/8 ≤ 17*g i/(8*g 4) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8*g 4)]
    fin_cases i <;> norm_num [negativeLap] <;> nlinarith
  have hu : 17*g i/(8*g 4) ≤ (negativeLap i : ℝ)+7/8 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8*g 4)]
    fin_cases i <;> norm_num [negativeLap] <;> nlinarith
  have he : g i * (17/g 4/8) = 17*g i/(8*g 4) := by field_simp; ring
  rw [he]
  exact clear_of_window (negativeLap i) hl hu

theorem hull_clear_point {g : Fin 7 → ℝ} (h : Hull g) :
    ∃ R : ℝ, 1 ≤ R ∧ R ≤ 7 ∧
      ∀ i, (1/8 : ℝ) ≤ distInt (g i * (R/8)) := by
  have hb := h
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  by_cases hs : 7*g 4 ≤ g 6
  · have hp : (0 : ℝ) < g 6 := by linarith
    refine ⟨49/g 6, ?_, ?_, positive_endpoint_clear h hs⟩
    · rw [le_div_iff₀ hp]; nlinarith
    · rw [div_le_iff₀ hp]; nlinarith
  · have hp : (0 : ℝ) < g 4 := by linarith
    refine ⟨17/g 4, ?_, ?_, negative_endpoint_clear h (by linarith)⟩
    · rw [le_div_iff₀ hp]; nlinarith
    · rw [div_le_iff₀ hp]; nlinarith

#print axioms positive_endpoint_clear
#print axioms negative_endpoint_clear
#print axioms hull_clear_point
end N8Review.H1Hull
