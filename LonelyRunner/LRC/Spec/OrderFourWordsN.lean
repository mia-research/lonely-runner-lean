import LonelyRunner.LRC.Spec.OrderThreePlaceN

/-!
# Order four: the handover lemma behind the cascade's word set

2026-12-12.  Companion to `docs/n8/lower/ORDER4_DISPLACEMENT_v1.md`.

* `clear_of_between_n` — a point of `[k + 1/n, k + 1 − 1/n]` is at distance at least `1/n` from
  every integer.
* `slower_clear_after_faster_exit` — every `n ≥ 4`.  A reading `x` sits at its own opening at `t`
  (`x·t = P + 1/n`); a reading `y ≥ x` is in the way at `t` (within `1/n` of `Q`).  At `y`'s opening
  `t' = (Q + 1/n)/y` the reading `x` is still clear: it has moved by at most `(x/y)` times `y`'s
  exit distance, which is less than `2/n`, so `x·t' ∈ [P + 1/n, P + 3/n)`, inside its clear arc
  when `3/n ≤ 1 − 1/n`.

* `faster_after_slower_lands` — order four, at most three readings: if a reading `x` sits at its
  own opening, a faster reading `y` is in the way there, and the slowest reading `a` is clear at
  `y`'s opening, then `y`'s opening is lonely.  A faster setter after a slower one is terminal.
* `word_set` — order four, at most three positive readings, slowest `a`, from the bound
  `1/(4a)`: the cascade's chain is one of the words `−, x₁, x₁x₂, x₁x₂x₁`, with every setter
  `≠ a`, consecutive setters distinct, a two-move chain landing at once when `x₁ < x₂`, and a
  three-move chain only when `x₂ < x₁`, its third setter being `x₁` (the word `srs`).  With
  `r < s` the readings other than `a`, these are exactly `−, r, s, rs, sr, srs`.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderFourWords

open ConstructionN

theorem clear_of_between_n {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (k : ℤ) (h1 : (k : ℝ) + (n : ℝ)⁻¹ ≤ x)
    (h2 : x ≤ (k : ℝ) + 1 - (n : ℝ)⁻¹) : (n : ℝ)⁻¹ ≤ circDist x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hh : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hn0 (by norm_num)]; norm_num; exact_mod_cast hn
  have hh0 : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  have hfl : ⌊x⌋ = k := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have hf : Int.fract x = x - k := by rw [Int.fract, hfl]
  unfold circDist
  rw [hf]
  apply le_min <;> linarith

/-- **A slower reading at its own opening stays clear through a faster reading's exit**
(`n ≥ 4`). -/
theorem slower_clear_after_faster_exit {n : ℕ} (hn : 4 ≤ n) {x y t : ℝ} {P Q : ℤ}
    (hx : 0 < x) (hxy : x ≤ y) (hxt : x * t = P + (n : ℝ)⁻¹) (hy : |y * t - Q| < (n : ℝ)⁻¹) :
    (n : ℝ)⁻¹ ≤ circDist (x * (((Q : ℝ) + (n : ℝ)⁻¹) / y)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  set h : ℝ := (n : ℝ)⁻¹ with hh
  have h4 : 4 * h ≤ 1 := by
    rw [hh, ← div_eq_mul_inv, div_le_one hn0]; exact_mod_cast hn
  have hh0 : 0 < h := inv_pos.mpr hn0
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hy
  set t' := ((Q : ℝ) + h) / y with ht'
  have hyt' : y * t' = Q + h := by rw [ht']; field_simp
  -- y's exit distance lies in (0, 2h)
  have hd0 : 0 < y * t' - y * t := by rw [hyt']; linarith
  have hd2 : y * t' - y * t < 2 * h := by rw [hyt']; linarith
  have htt : t < t' := by
    have : y * t < y * t' := by linarith
    exact lt_of_mul_lt_mul_left this hy0.le
  -- x moves by at most as much as y
  have hxd0 : 0 ≤ x * t' - x * t := by nlinarith
  have hxd : x * t' - x * t ≤ y * t' - y * t := by nlinarith
  apply clear_of_between_n (by omega) P
  · linarith
  · linarith

/-! ## The word set at order four -/

open MomentIterationN TerminationThree TerminationFour

/-- `t` is an opening of the reading `x` at threshold `1/4`. -/
def IsOpening4 (x t : ℝ) : Prop := ∃ k : ℤ, x * t = k + ((4 : ℕ) : ℝ)⁻¹

theorem opening_clear {x t : ℝ} (h : IsOpening4 x t) : ((4 : ℕ) : ℝ)⁻¹ ≤ circDist (x * t) := by
  obtain ⟨k, hk⟩ := h
  rw [hk]
  have h4 : ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
  exact clear_of_between_n (by norm_num) k le_rfl (by rw [h4]; linarith)

theorem isOpening_of_eq {x t : ℝ} (hx : 0 < x) {k : ℤ} (ht : t = ((k : ℝ) + ((4 : ℕ) : ℝ)⁻¹) / x) :
    IsOpening4 x t := ⟨k, by rw [ht]; field_simp⟩

/-- **A faster setter after a slower one is terminal** (order four, at most three readings). -/
theorem faster_after_slower_lands {ds : Finset ℝ} (hpos : ∀ d ∈ ds, 0 < d) (hcard : ds.card ≤ 3)
    {a x y t : ℝ} {P Q : ℤ} (ha : a ∈ ds) (hx : x ∈ ds) (hy : y ∈ ds) (hxa : x ≠ a) (hya : y ≠ a)
    (hxy : x < y) (hxt : x * t = P + ((4 : ℕ) : ℝ)⁻¹) (hyt : |y * t - Q| < ((4 : ℕ) : ℝ)⁻¹)
    (haclear : ((4 : ℕ) : ℝ)⁻¹ ≤ circDist (a * (((Q : ℝ) + ((4 : ℕ) : ℝ)⁻¹) / y))) :
    Lonely 4 ds (((Q : ℝ) + ((4 : ℕ) : ℝ)⁻¹) / y) := by
  have hy0 := hpos y hy
  intro d hd
  rcases mem_three hcard ha hx hy (Ne.symm hxa) (Ne.symm hya) (ne_of_lt hxy) d hd with
    rfl | rfl | rfl
  · exact haclear
  · exact slower_clear_after_faster_exit le_rfl (hpos d hd) hxy.le hxt hyt
  · exact opening_clear (isOpening_of_eq hy0 rfl)

/-- **The word set at order four.** -/
theorem word_set {ds : Finset ℝ} (hpos : ∀ d ∈ ds, 0 < d) (hcard : ds.card ≤ 3) {a : ℝ}
    (ha : a ∈ ds) (hmin : ∀ d ∈ ds, a ≤ d) :
    let t0 := 1 / ((4 : ℕ) * a)
    let t1 := move 4 ds t0
    let t2 := move 4 ds t1
    let t3 := move 4 ds t2
    t1 = t0 ∨
    ∃ x₁ ∈ ds, x₁ ≠ a ∧ IsOpening4 x₁ t1 ∧
      (t2 = t1 ∨ ∃ x₂ ∈ ds, x₂ ≠ a ∧ x₂ ≠ x₁ ∧ IsOpening4 x₂ t2 ∧
        ((x₁ < x₂ ∧ t3 = t2) ∨
         (x₂ < x₁ ∧ (t3 = t2 ∨ (IsOpening4 x₁ t3 ∧ move 4 ds t3 = t3))))) := by
  intro t0 t1 t2 t3
  have ha0 := hpos a ha
  have h4 : ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
  obtain ⟨hstop, hT⟩ := four_stops_within_three_moves hpos hcard ha hmin
  have hstop' : move 4 ds t3 = t3 := hstop
  have hT' : a * t3 < 3 / 4 := hT
  have h01 : t0 ≤ t1 := le_move ds t0
  have h12 : t1 ≤ t2 := le_move ds t1
  have h23 : t2 ≤ t3 := le_move ds t2
  have hat0 : a * t0 = 1 / 4 := by simp only [t0]; push_cast; field_simp
  -- the slowest reading is clear at every visited instant
  have aclear : ∀ t, t0 ≤ t → t ≤ t3 → ((4 : ℕ) : ℝ)⁻¹ ≤ circDist (a * t) := by
    intro t h1 h2
    apply clear_in_window
    · have := mul_le_mul_of_nonneg_left h1 ha0.le; linarith
    · have := mul_le_mul_of_nonneg_left h2 ha0.le; linarith
  have anot : ∀ t, t0 ≤ t → t ≤ t3 → ∀ k : ℤ, ¬ |a * t - k| < ((4 : ℕ) : ℝ)⁻¹ := by
    intro t h1 h2 k hk
    exact absurd (aclear t h1 h2) (not_le.mpr (inWay_of_near hk))
  -- move 1
  rcases step_cases (n := 4) hpos t0 with e1 | ⟨x₁, hx₁, k₁, hk₁, e1⟩
  · exact Or.inl e1
  right
  have hx₁0 := hpos x₁ hx₁
  have hx₁a : x₁ ≠ a := by
    rintro rfl; exact anot t0 le_rfl (h01.trans (h12.trans h23)) k₁ hk₁
  have ho1 : IsOpening4 x₁ t1 := isOpening_of_eq hx₁0 e1
  refine ⟨x₁, hx₁, hx₁a, ho1, ?_⟩
  -- move 2
  rcases step_cases (n := 4) hpos t1 with e2 | ⟨x₂, hx₂, k₂, hk₂, e2⟩
  · exact Or.inl e2
  right
  have hx₂0 := hpos x₂ hx₂
  have hx₂a : x₂ ≠ a := by
    rintro rfl; exact anot t1 h01 (h12.trans h23) k₂ hk₂
  have hx₂₁ : x₂ ≠ x₁ := by
    rintro rfl
    exact not_inWay_at_own_opening hx₁0 k₁ (by rw [← e1]; exact inWay_of_near hk₂)
  have ho2 : IsOpening4 x₂ t2 := isOpening_of_eq hx₂0 e2
  refine ⟨x₂, hx₂, hx₂a, hx₂₁, ho2, ?_⟩
  obtain ⟨P₁, hP₁⟩ := ho1
  rcases lt_or_gt_of_ne hx₂₁ with hlt | hgt
  · -- x₂ < x₁: the slower after the faster; at most one more move, by x₁
    right
    refine ⟨hlt, ?_⟩
    rcases step_cases (n := 4) hpos t2 with e3 | ⟨x₃, hx₃, k₃, hk₃, e3⟩
    · exact Or.inl e3
    right
    have hx₃a : x₃ ≠ a := by
      rintro rfl; exact anot t2 (h01.trans h12) h23 k₃ hk₃
    have hx₃₂ : x₃ ≠ x₂ := by
      rintro rfl
      exact not_inWay_at_own_opening hx₂0 k₂ (by rw [← e2]; exact inWay_of_near hk₃)
    have hx₃₁ : x₃ = x₁ := by
      rcases mem_three hcard ha hx₁ hx₂ (Ne.symm hx₁a) (Ne.symm hx₂a) (Ne.symm hx₂₁) x₃ hx₃ with
        h | h | h
      · exact absurd h hx₃a
      · exact h
      · exact absurd h hx₃₂
    subst hx₃₁
    exact ⟨isOpening_of_eq hx₁0 e3, hstop'⟩
  · -- x₁ < x₂: the faster after the slower; terminal
    left
    refine ⟨hgt, ?_⟩
    have hl : Lonely 4 ds t2 := by
      change Lonely 4 ds (move 4 ds t1)
      rw [e2]
      exact faster_after_slower_lands hpos hcard ha hx₁ hx₂ hx₁a hx₂a hgt hP₁ hk₂
        (by rw [← e2]; exact aclear t2 (h01.trans h12) h23)
    exact TerminationThree.move_eq_self_of_lonely hl

end LRC.SpecN.OrderFourWords
