import Parent2529CascadeV3

/-! The terminal G phase of the one recorded parent. The guard is the
cross-multiplied chronological condition supplied by its actual incoming
top-reader handover; it is an ordinary hypothesis, not universal coverage. -/
namespace N8Review.Parent2529Terminal
open Fresh Fresh.Cascade Fresh.Localisation N8Review.Parent2529CascadeV3

def terminalLap : Fin 7 → ℤ := ![0,0,0,0,1,1,5]

theorem terminal_clear {g : Fin 7 → ℝ} (hp : Parent g)
    (hguard : 9*g 6 ≤ 41*g 4) :
    ∀ i, (1/8 : ℝ) ≤ distInt (g i * (41/g 6/8)) := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have hpos : (0 : ℝ) < g 6 := by linarith
  intro i
  have hl : (terminalLap i : ℝ)+1/8 ≤ 41*g i/(8*g 6) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8*g 6)]
    fin_cases i
    · change (((0 : ℤ) : ℝ)+1/8) * (8*g 6) ≤ 41*g 0
      norm_num <;> linarith
    · change (((0 : ℤ) : ℝ)+1/8) * (8*g 6) ≤ 41*g 1
      norm_num <;> linarith
    · change (((0 : ℤ) : ℝ)+1/8) * (8*g 6) ≤ 41*g 2
      norm_num <;> linarith
    · change (((0 : ℤ) : ℝ)+1/8) * (8*g 6) ≤ 41*g 3
      norm_num <;> linarith
    · change (((1 : ℤ) : ℝ)+1/8) * (8*g 6) ≤ 41*g 4
      norm_num <;> linarith
    · change (((1 : ℤ) : ℝ)+1/8) * (8*g 6) ≤ 41*g 5
      norm_num <;> linarith
    · change (((5 : ℤ) : ℝ)+1/8) * (8*g 6) ≤ 41*g 6
      norm_num <;> linarith
  have hu : 41*g i/(8*g 6) ≤ (terminalLap i : ℝ)+7/8 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8*g 6)]
    fin_cases i
    · change 41*g 0 ≤ (((0 : ℤ) : ℝ)+7/8) * (8*g 6)
      norm_num <;> linarith
    · change 41*g 1 ≤ (((0 : ℤ) : ℝ)+7/8) * (8*g 6)
      norm_num <;> linarith
    · change 41*g 2 ≤ (((0 : ℤ) : ℝ)+7/8) * (8*g 6)
      norm_num <;> linarith
    · change 41*g 3 ≤ (((0 : ℤ) : ℝ)+7/8) * (8*g 6)
      norm_num <;> linarith
    · change 41*g 4 ≤ (((1 : ℤ) : ℝ)+7/8) * (8*g 6)
      norm_num <;> linarith
    · change 41*g 5 ≤ (((1 : ℤ) : ℝ)+7/8) * (8*g 6)
      norm_num <;> linarith
    · change 41*g 6 ≤ (((5 : ℤ) : ℝ)+7/8) * (8*g 6)
      norm_num <;> linarith
  have he : g i * (41/g 6/8) = 41*g i/(8*g 6) := by field_simp
  rw [he]
  exact clear_of_window (terminalLap i) hl hu

theorem terminal_isMove_self {g : Fin 7 → ℝ} (hp : Parent g)
    (hguard : 9*g 6 ≤ 41*g 4) :
    IsMove (readings g) (41/g 6/8) (41/g 6/8) := by
  refine Or.inl ⟨?_, rfl⟩
  intro d hd hw
  obtain ⟨i, hi⟩ := reading_index_of_mem hd
  rw [← hi] at hw
  exact (not_lt_of_ge (terminal_clear hp hguard i)) hw

theorem terminal_step_fixed {g : Fin 7 → ℝ} (hp : Parent g)
    (hguard : 9*g 6 ≤ 41*g 4) :
    step (readings g) (41/g 6/8) = 41/g 6/8 :=
  (isMove_unique (isMove_step _ _) (terminal_isMove_self hp hguard))

#print axioms terminal_clear
#print axioms terminal_isMove_self
#print axioms terminal_step_fixed
end N8Review.Parent2529Terminal

