import Fresh.CoreWidthBlocks
import Fresh.NativeOrders
import Fresh.CascadeBlockGaps

namespace Fresh

open CascadeBlockGaps CoreWidth

/-- A positive isolation time for all seven readings, at the order-eight threshold. -/
def ClearAnyTime (g : Fin 7 → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ i, (1 / 8 : ℝ) ≤ distInt (g i * t)

private theorem separatedPrefix {k : ℕ} (hk : 0 < k) (hk7 : k ≤ 7)
    (core : NativeLRC k) {g : Fin 7 → ℝ} (positive : ∀ i, 0 < g i)
    (ordered : Monotone g) {cut : Fin 7} (hcut : cut.val + 1 = k)
    {F : Finset ℝ} (tail : ∀ i : Fin 7, k ≤ i.val → g i ∈ F)
    {width : ℝ} (gap : ClearGap F width)
    (fit : width ≤ 2 * ((1 / ((k : ℝ) + 1) - 1 / 8) / g cut)) :
    ClearAnyTime g := by
  classical
  let f (i : Fin k) := g (Fin.castLE hk7 i)
  let C := Finset.univ.image f
  have hne : C.Nonempty := ⟨f ⟨0, hk⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hpos : ∀ d ∈ C, 0 < d := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact positive _
  have hcard : C.card ≤ k := Finset.card_image_le.trans (by simp)
  have hcap : ∀ d ∈ C, d ≤ g cut := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    apply ordered
    change i.val ≤ cut.val
    have := i.isLt
    omega
  obtain ⟨t, ht, hc⟩ := block_exists core hne hpos hcard hcap (F := F) (by
    intro l r length
    obtain ⟨u, hu, hu', clear⟩ := gap l
    exact ⟨u, hu, by linarith, clear⟩)
  refine ⟨t, ht, fun i => hc (g i) (Finset.mem_union.mpr ?_)⟩
  by_cases hi : i.val < k
  · exact Or.inl (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩)
  · exact Or.inr (tail i (by omega))

theorem clearAnyTime_of_last_gap {g : Fin 7 → ℝ} (positive : ∀ i, 0 < g i)
    (ordered : Monotone g) (gap : 7 * g 5 ≤ g 6) : ClearAnyTime g := by
  apply separatedPrefix (k := 6) (by decide) (by decide)
    (by
      unfold NativeLRC
      norm_num
      exact fun _ hp hc => NativeOrders.clear_seven hp hc)
    positive ordered (cut := 5) (by decide) (F := {g 6})
  · intro i hi
    have : i = 6 := Fin.ext (by have := i.isLt; dsimp; omega)
    simp [this]
  · exact single_gap (positive 6)
  · have hp := positive 5
    convert one_div_le_one_div_of_le (by positivity : 0 < 4 * (7*g 5))
      (mul_le_mul_of_nonneg_left gap (by norm_num : (0 : ℝ) ≤ 4)) using 1
    norm_num
    ring

private theorem appendPair {g : Fin 7 → ℝ} (positive : ∀ i, 0 < g i)
    (ordered : Monotone g) {w : ℝ} (gap : ClearGap {g 5, g 6} w)
    (fit : w ≤ 1 / (12 * g 4)) : ClearAnyTime g := by
  apply separatedPrefix (k := 5) (by decide) (by decide)
    (by
      unfold NativeLRC
      norm_num
      exact fun _ hp hc => NativeOrders.clear_six hp hc)
    positive ordered (cut := 4) (by decide) (F := {g 5, g 6})
  · intro i hi
    fin_cases i <;> simp_all
  · exact gap
  · convert fit using 1
    norm_num
    ring

theorem clearAnyTime_of_pair_gap {g : Fin 7 → ℝ} (positive : ∀ i, 0 < g i)
    (ordered : Monotone g) (gap : 6 * g 4 ≤ g 5) : ClearAnyTime g := by
  have hp := positive 4
  exact appendPair positive ordered (pair_gap_half (positive 5) (ordered (by decide)))
    (one_div_le_one_div_of_le (by positivity) (by linarith : 12 * g 4 ≤ 2 * g 5))

/-- The pair's wait shrinks when the last reading is faster. Combined
with the singleton rule this bounds the top by 27 times the fifth
reading on any failure. -/
theorem clearAnyTime_of_top_gap {g : Fin 7 → ℝ} (positive : ∀ i, 0 < g i)
    (ordered : Monotone g) (gap : 27 * g 4 ≤ g 6) : ClearAnyTime g := by
  by_cases hlast : 7 * g 5 ≤ g 6
  · exact clearAnyTime_of_last_gap positive ordered hlast
  have hp₄ := positive 4
  have hp₅ := positive 5
  have hp₆ := positive 6
  have hstrict := lt_of_not_ge hlast
  have horder : g 5 ≤ g 6 := ordered (by decide)
  have hfast : 1 / (4 * g 6) ≤ 1 / (4 * g 5) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hshort : 1 / (4 * g 6) ≤ 3 / (4 * g 5) := by
    calc
      _ ≤ 1 / (4 * g 5) := hfast
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  apply appendPair positive ordered (insert_gap (positive 5) hshort (single_gap (positive 6)))
  have ha : 1 / (4 * g 5) ≤ 7 / (4 * g 6) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith
  have hb : 9 / (4 * g 6) ≤ 1 / (12 * g 4) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    linarith
  rw [show (7 : ℝ) / (4 * g 6) = 7 * (1 / (4 * g 6)) by ring] at ha
  rw [show (9 : ℝ) / (4 * g 6) = 9 * (1 / (4 * g 6)) by ring] at hb
  linarith

private theorem appendTriple {g : Fin 7 → ℝ} (positive : ∀ i, 0 < g i)
    (ordered : Monotone g) {w : ℝ} (gap : ClearGap {g 4, g 5, g 6} w)
    (fit : w ≤ 3 / (20 * g 3)) : ClearAnyTime g := by
  apply separatedPrefix (k := 4) (by decide) (by decide)
    (by
      unfold NativeLRC
      norm_num
      exact fun _ hp hc => NativeOrders.clear_five hp hc)
    positive ordered (cut := 3) (by decide) (F := {g 4, g 5, g 6})
  · intro i hi
    fin_cases i <;> simp_all
  · exact gap
  · convert fit using 1
    norm_num
    ring

theorem clearAnyTime_of_triple_gap {g : Fin 7 → ℝ} (positive : ∀ i, 0 < g i)
    (ordered : Monotone g) (gap : (25 / 3 : ℝ) * g 3 ≤ g 4) : ClearAnyTime g := by
  have hp₃ := positive 3
  have hp₄ := positive 4
  have h45 : g 4 ≤ g 5 := ordered (by decide)
  have h56 : g 5 ≤ g 6 := ordered (by decide)
  apply appendTriple positive ordered (triple_gap hp₄ h45 h56)
  have h1 : 1 / g 5 ≤ 1 / g 4 := one_div_le_one_div_of_le hp₄ h45
  have h2 : 5 / (4 * g 4) ≤ 3 / (20 * g 3) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
  have eq : (1 : ℝ) / g 4 + 1 / (4 * g 4) = 5 / (4 * g 4) := by ring
  linarith

/-- Combine the three different append widths before eliminating the
two intermediate rates. The top rate then has a direct bound in terms
of the fourth reading. -/
theorem clearAnyTime_of_fourth_to_top_gap {g : Fin 7 → ℝ} (positive : ∀ i, 0 < g i)
    (ordered : Monotone g) (gap : 75 * g 3 ≤ g 6) : ClearAnyTime g := by
  by_cases htop : 27 * g 4 ≤ g 6
  · exact clearAnyTime_of_top_gap positive ordered htop
  by_cases hlast : 7 * g 5 ≤ g 6
  · exact clearAnyTime_of_last_gap positive ordered hlast
  have hp₃ := positive 3
  have hp₄ := positive 4
  have hp₅ := positive 5
  have hp₆ := positive 6
  apply appendTriple positive ordered
    (triple_gap_weighted hp₄ (ordered (by decide)) (ordered (by decide)))
  have ha : 1 / (4 * g 4) ≤ 27 * (1 / (4 * g 6)) := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith [lt_of_not_ge htop])
  have hb : 1 / (4 * g 5) ≤ 7 * (1 / (4 * g 6)) := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith [lt_of_not_ge hlast])
  have hc : 45 * (1 / (4 * g 6)) ≤ 3 / (20 * g 3) := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
  rw [show (2 : ℝ) / (4 * g 5) = 2 * (1 / (4 * g 5)) by ring,
    show (4 : ℝ) / (4 * g 6) = 4 * (1 / (4 * g 6)) by ring]
  linarith

/-- Beyond the separated cases, the four fastest rates are comparable.
This applies with real speeds, repeated readings, and at the equality
cutoffs of the positive results above. -/
theorem comparable_top_of_failure {g : Fin 7 → ℝ} (positive : ∀ i, 0 < g i)
    (ordered : Monotone g) (failure : ¬ ClearAnyTime g) :
    g 4 < (25 / 3 : ℝ) * g 3 ∧ g 5 < 6 * g 4 ∧
    g 6 < 7 * g 5 ∧ g 6 < 27 * g 4 ∧ g 6 < 75 * g 3 :=
  ⟨lt_of_not_ge fun h => failure (clearAnyTime_of_triple_gap positive ordered h),
    lt_of_not_ge fun h => failure (clearAnyTime_of_pair_gap positive ordered h),
    lt_of_not_ge fun h => failure (clearAnyTime_of_last_gap positive ordered h),
    lt_of_not_ge fun h => failure (clearAnyTime_of_top_gap positive ordered h),
    lt_of_not_ge fun h => failure (clearAnyTime_of_fourth_to_top_gap positive ordered h)⟩

#print axioms comparable_top_of_failure

end Fresh
