import LonelyRunner.LRC.Spec.OrderFourPlaceN

/-!
# Order four: the six regions in Lean, and the chain without the stopping bound

2026-12-12.  Companion to `docs/n8/lower/ORDER4_DISPLACEMENT_v4.md` §4A, §4B.

Readings in units of the slowest one: `ds = {1, r, s}` with `1 < r < s`; the bound is `t₀ = 1/4`.
`h = 1/4` is the threshold.

* `move_eq_of_max` — the move is the exit of a reading `z` in the way whenever no reading in the
  way exits later (the cascade's max-exit rule as an equation).
* `chain_places` — from `t₀`, the third iterate `T` is fixed, lonely, below `3/4`, and is `t₀` or an
  opening `(k + 1/4)/r` or `(k + 1/4)/s`.  The slowest reading's clearance comes from the
  view-coordinate inequalities `slow_coord_step`, `slow_window_two`, `slow_window_srs`; the proof
  does not use `four_stops_within_three_moves`.
* `row_none`, `row_s`, `row_sr`, `row_srs`, `row_r`, `row_rs` — the table of §4A: each region's
  conditions, stated as the cascade's in-the-way tests at the visited instants, give its word and
  its place, with every intermediate instant and the fixed landing.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderFourRegions

open ConstructionN MomentIterationN TerminationThree TerminationFour
open LRC.SpecN.OrderFourWords LRC.SpecN.OrderFourPlace

local notation "h₄" => ((4 : ℕ) : ℝ)⁻¹

theorem h4_eq : h₄ = 1 / 4 := by norm_num

/-- **The max-exit rule as an equation.** -/
theorem move_eq_of_max {ds : Finset ℝ} {z t : ℝ} {K : ℤ} (hz : z ∈ ds) (hz0 : 0 < z)
    (hw : |z * t - K| < h₄)
    (hmax : ∀ d ∈ ds, inWay 4 d t → nextOpening 4 d t ≤ ((K : ℝ) + h₄) / z) :
    move 4 ds t = ((K : ℝ) + h₄) / z := by
  have he : nextOpening 4 z t = ((K : ℝ) + h₄) / z := nextOpening_eq hz0 hw
  have hwz : inWay 4 z t := inWay_of_near hw
  apply le_antisymm
  · rcases move_eq_self_or_opening (n := 4) ds t with h | ⟨d, hd, hdw, hm⟩
    · rw [h, ← he]; exact (lt_nextOpening hz0 hwz).le
    · rw [hm]; exact hmax d hd hdw
  · rw [← he]; exact nextOpening_le_move hz hwz

theorem not_inWay_of_clear {d t : ℝ} (h : h₄ ≤ circDist (d * t)) : ¬ inWay 4 d t :=
  fun hw => absurd h (not_le.mpr hw)

/-- Scaling a lap condition to `R = 4t` coordinates. -/
theorem toR {z t : ℝ} {K : ℤ} (h : |z * t - K| < h₄) : |z * (4 * t) - 4 * K| < 1 := by
  rw [h4_eq] at h
  have e : z * (4 * t) - 4 * K = 4 * (z * t - K) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith

theorem four_opening {x : ℝ} (hx : 0 < x) (k : ℤ) :
    4 * (((k : ℝ) + h₄) / x) = (4 * k + 1) / x := by
  rw [h4_eq]; field_simp

theorem opening_mul {x : ℝ} (hx : 0 < x) (k : ℤ) : x * (((k : ℝ) + h₄) / x) = k + h₄ := by
  field_simp

/-- The slowest reading is clear while `R = 4t ∈ [1, 3]`. -/
theorem one_clear {t : ℝ} (h1 : 1 ≤ 4 * t) (h3 : 4 * t ≤ 3) : h₄ ≤ circDist (1 * t) :=
  clear_in_window (by linarith) (by linarith)

theorem one_not_near {t : ℝ} (h1 : 1 ≤ 4 * t) (h3 : 4 * t ≤ 3) (k : ℤ) : ¬ |1 * t - k| < h₄ :=
  fun hk => absurd (one_clear h1 h3) (not_le.mpr (inWay_of_near hk))

section
variable {r s : ℝ}

theorem mem_ds {d : ℝ} (hd : d ∈ ({1, r, s} : Finset ℝ)) : d = 1 ∨ d = r ∨ d = s := by
  simpa using hd

theorem pos_ds (hr : 1 < r) (hrs : r < s) : ∀ d ∈ ({1, r, s} : Finset ℝ), 0 < d := by
  intro d hd
  rcases mem_ds hd with rfl | rfl | rfl <;> linarith

theorem card_ds : ({1, r, s} : Finset ℝ).card ≤ 3 := Finset.card_le_three

/-- **The chain lands at a place, without the stopping bound.** -/
theorem chain_places (hr : 1 < r) (hrs : r < s) :
    let ds : Finset ℝ := {1, r, s}
    let t0 : ℝ := 1 / 4
    let t1 := move 4 ds t0
    let t2 := move 4 ds t1
    let t3 := move 4 ds t2
    move 4 ds t3 = t3 ∧ Lonely 4 ds t3 ∧ t3 < 3 / 4 ∧
      (t3 = t0 ∨ ∃ k : ℤ, t3 = ((k : ℝ) + h₄) / r ∨ t3 = ((k : ℝ) + h₄) / s) := by
  intro ds t0 t1 t2 t3
  have hpos : ∀ d ∈ ds, 0 < d := pos_ds hr hrs
  have hcard : ds.card ≤ 3 := card_ds
  have h1 : (1 : ℝ) ∈ ds := by simp [ds]
  have ht0 : 4 * t0 = 1 := by norm_num [t0]
  have place_of : ∀ x ∈ ds, x ≠ 1 → ∀ k : ℤ,
      ∃ k' : ℤ, ((k : ℝ) + h₄) / x = ((k' : ℝ) + h₄) / r ∨
        ((k : ℝ) + h₄) / x = ((k' : ℝ) + h₄) / s := by
    intro x hx hx1 k
    rcases mem_ds hx with rfl | rfl | rfl
    · exact absurd rfl hx1
    · exact ⟨k, Or.inl rfl⟩
    · exact ⟨k, Or.inr rfl⟩
  -- move 1
  rcases step_cases (n := 4) hpos t0 with e1 | ⟨x₁, hx₁, k₁, hk₁, e1⟩
  · have e2 : t1 = t0 := e1
    have f2 : t2 = t0 := by simp only [t2, e2, e1]
    have f3 : t3 = t0 := by simp only [t3, f2, e1]
    refine ⟨by rw [f3]; exact e1, by rw [f3]; exact lonely_of_fixed hpos e1,
      by rw [f3]; norm_num [t0], Or.inl f3⟩
  have hx₁0 := hpos x₁ hx₁
  have hx₁1 : x₁ ≠ 1 := by
    rintro rfl; exact one_not_near (by linarith) (by linarith) k₁ hk₁
  have hx₁ge : 1 ≤ x₁ := by
    rcases mem_ds hx₁ with h | h | h
    · exact absurd h hx₁1
    · linarith
    · linarith
  have hR0 : |x₁ * 1 - 4 * k₁| < 1 := by have := toR hk₁; rwa [ht0] at this
  obtain ⟨-, hR1lo, hR1hi⟩ := slow_coord_step hx₁0 (by linarith) hR0
  have ht1e : t1 = ((k₁ : ℝ) + h₄) / x₁ := e1
  have hR1 : 4 * t1 = (4 * k₁ + 1) / x₁ := by rw [ht1e, four_opening hx₁0]
  -- move 2
  rcases step_cases (n := 4) hpos t1 with e2 | ⟨x₂, hx₂, k₂, hk₂, e2⟩
  · have f2 : t2 = t1 := e2
    have f3 : t3 = t1 := by simp only [t3, f2, e2]
    obtain ⟨k', hk'⟩ := place_of x₁ hx₁ hx₁1 k₁
    refine ⟨by rw [f3]; exact e2, by rw [f3]; exact lonely_of_fixed hpos e2, ?_, Or.inr ⟨k', ?_⟩⟩
    · rw [f3]; linarith
    · rw [f3, ht1e]; exact hk'
  have hx₂0 := hpos x₂ hx₂
  have hx₂1 : x₂ ≠ 1 := by
    rintro rfl; exact one_not_near (by linarith) (by linarith) k₂ hk₂
  have hx₂₁ : x₂ ≠ x₁ := by
    rintro rfl
    exact not_inWay_at_own_opening hx₁0 k₁ (by rw [← ht1e]; exact inWay_of_near hk₂)
  have hx₂ge : 1 ≤ x₂ := by
    rcases mem_ds hx₂ with h | h | h
    · exact absurd h hx₂1
    · linarith
    · linarith
  have hk₂R : |x₂ * ((4 * k₁ + 1) / x₁) - 4 * k₂| < 1 := by
    have := toR hk₂; rwa [hR1] at this
  obtain ⟨hR2lo, -, hR2hi⟩ := slow_window_two hx₁ge hx₂ge hR0 hk₂R
  have ht2e : t2 = ((k₂ : ℝ) + h₄) / x₂ := e2
  have hR2 : 4 * t2 = (4 * k₂ + 1) / x₂ := by rw [ht2e, four_opening hx₂0]
  have hP₁ : x₁ * t1 = k₁ + h₄ := by rw [ht1e]; exact opening_mul hx₁0 k₁
  rcases lt_or_gt_of_ne hx₂₁ with hlt | hgt
  · -- x₂ < x₁ (`s` then `r`)
    rcases step_cases (n := 4) hpos t2 with e3 | ⟨x₃, hx₃, k₃, hk₃, e3⟩
    · have f3 : t3 = t2 := e3
      obtain ⟨k', hk'⟩ := place_of x₂ hx₂ hx₂1 k₂
      refine ⟨by rw [f3]; exact e3, by rw [f3]; exact lonely_of_fixed hpos e3, ?_, Or.inr ⟨k', ?_⟩⟩
      · rw [f3]; linarith
      · rw [f3, ht2e]; exact hk'
    have hx₃1 : x₃ ≠ 1 := by
      rintro rfl; exact one_not_near (by linarith) (by linarith) k₃ hk₃
    have hx₃₂ : x₃ ≠ x₂ := by
      rintro rfl
      exact not_inWay_at_own_opening hx₂0 k₂ (by rw [← ht2e]; exact inWay_of_near hk₃)
    have hx₃₁ : x₃ = x₁ := by
      rcases mem_three hcard h1 hx₁ hx₂ (Ne.symm hx₁1) (Ne.symm hx₂1) (Ne.symm hx₂₁) x₃ hx₃ with
        h | h | h
      · exact absurd h hx₃1
      · exact h
      · exact absurd h hx₃₂
    subst hx₃₁
    have ht3e : t3 = ((k₃ : ℝ) + h₄) / x₃ := e3
    -- the `srs` bound in view coordinates
    have hb : |(4 * k₁ + 1) * x₂ / x₃ - 4 * k₂| < 1 := by
      have e : x₂ * ((4 * (k₁ : ℝ) + 1) / x₃) = (4 * k₁ + 1) * x₂ / x₃ := by ring
      rw [← e]; exact hk₂R
    have hc : |(4 * k₂ + 1) * x₃ / x₂ - 4 * k₃| < 1 := by
      have := toR hk₃
      rw [hR2] at this
      have e : x₃ * ((4 * (k₂ : ℝ) + 1) / x₂) = (4 * k₂ + 1) * x₃ / x₂ := by ring
      rwa [e] at this
    obtain ⟨-, hR3⟩ := slow_window_srs hx₂ge hlt (by rwa [mul_one] at hR0) hb hc
    have hR3e : 4 * t3 = (4 * k₃ + 1) / x₃ := by rw [ht3e, four_opening hx₁0]
    have hx₃R2 : 1 ≤ x₃ * ((4 * k₂ + 1) / x₂) := by nlinarith
    have hk₃R : |x₃ * ((4 * k₂ + 1) / x₂) - 4 * k₃| < 1 := by
      have := toR hk₃; rwa [hR2] at this
    obtain ⟨-, hR3lo, -⟩ := slow_coord_step hx₁0 hx₃R2 hk₃R
    have hl : Lonely 4 ds t3 := by
      intro d hd
      rcases mem_three hcard h1 hx₃ hx₂ (Ne.symm hx₁1) (Ne.symm hx₂1) (Ne.symm hx₂₁) d hd with
        hd1 | hd2 | hd3
      · rw [hd1]; exact one_clear (by rw [hR3e]; linarith) (by rw [hR3e]; linarith)
      · rw [hd2, ht3e]; exact opening_clear (isOpening_of_eq hx₁0 rfl)
      · have hP₂ : x₂ * t2 = k₂ + h₄ := by rw [ht2e]; exact opening_mul hx₂0 k₂
        rw [hd3, ht3e]
        exact slower_clear_after_faster_exit le_rfl hx₂0 hlt.le hP₂ hk₃
    have h3lt : 4 * t3 < 3 := by rw [hR3e]; exact hR3
    refine ⟨move_eq_self_of_lonely hl, hl, by linarith, ?_⟩
    obtain ⟨k', hk'⟩ := place_of x₃ hx₃ hx₁1 k₃
    exact Or.inr ⟨k', by rw [ht3e]; exact hk'⟩
  · -- x₁ < x₂ (`r` then `s`): terminal
    have hl : Lonely 4 ds t2 := by
      rw [ht2e]
      exact faster_after_slower_lands hpos hcard h1 hx₁ hx₂ hx₁1 hx₂1 hgt hP₁ hk₂
        (by rw [← ht2e]; exact one_clear (by rw [hR2]; linarith) (by rw [hR2]; linarith))
    have e3 : move 4 ds t2 = t2 := move_eq_self_of_lonely hl
    have f3 : t3 = t2 := e3
    obtain ⟨k', hk'⟩ := place_of x₂ hx₂ hx₂1 k₂
    refine ⟨by rw [f3]; exact e3, by rw [f3]; exact hl, by rw [f3]; linarith, Or.inr ⟨k', ?_⟩⟩
    rw [f3, ht2e]; exact hk'

/-! ## The table of §4A, row by row -/

theorem lonely_ds {t : ℝ} (h1 : h₄ ≤ circDist (1 * t)) (hrc : h₄ ≤ circDist (r * t))
    (hsc : h₄ ≤ circDist (s * t)) : Lonely 4 ({1, r, s} : Finset ℝ) t := by
  intro d hd
  rcases mem_ds hd with h | h | h <;> rw [h] <;> assumption

theorem one_clear_bound : h₄ ≤ circDist (1 * (1 / 4 : ℝ)) :=
  one_clear (by norm_num) (by norm_num)

/-- First lap in `R` coordinates: `|x − 4A| < 1` and the exit lies in `(1, 5/3)`. -/
theorem first_lap {x : ℝ} {A : ℤ} (hx : 1 ≤ x) (h : |x * (1 / 4) - A| < h₄) :
    |x * 1 - 4 * A| < 1 ∧ 1 < (4 * A + 1) / x ∧ (4 * A + 1) / x < 5 / 3 := by
  have hR0 : |x * 1 - 4 * A| < 1 := by
    have := toR h; rwa [show (4 : ℝ) * (1 / 4) = 1 by norm_num] at this
  obtain ⟨-, h1, h2⟩ := slow_coord_step (by linarith) (by linarith) hR0
  exact ⟨hR0, h1, by linarith⟩

theorem one_clear_at {x : ℝ} {k : ℤ} (hx : 0 < x) (hlo : 1 ≤ (4 * k + 1) / x)
    (hhi : (4 * k + 1) / x ≤ 3) : h₄ ≤ circDist (1 * (((k : ℝ) + h₄) / x)) :=
  one_clear (by rw [four_opening hx]; exact hlo) (by rw [four_opening hx]; exact hhi)

/-- Second lap: the slow coordinate after two moves lies in `(1, 3)`. -/
theorem second_lap {x y : ℝ} {A B : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hA : |x * 1 - 4 * A| < 1)
    (hB : |y * (((A : ℝ) + h₄) / x) - B| < h₄) :
    |y * ((4 * A + 1) / x) - 4 * B| < 1 ∧ 1 < (4 * B + 1) / y ∧ (4 * B + 1) / y < 3 := by
  have hBR : |y * ((4 * A + 1) / x) - 4 * B| < 1 := by
    have := toR hB; rwa [four_opening (by linarith)] at this
  obtain ⟨h1, -, h3⟩ := slow_window_two hx hy hA hBR
  exact ⟨hBR, h1, h3⟩

/-- The first move when `s` sets it (its exit is the larger one). -/
theorem first_s (hr : 1 < r) (hrs : r < s) {A : ℤ} (hs : |s * (1 / 4) - A| < h₄)
    (hrc : h₄ ≤ circDist (r * (1 / 4)) ∨
      ∃ B : ℤ, |r * (1 / 4) - B| < h₄ ∧ ((B : ℝ) + h₄) / r ≤ ((A : ℝ) + h₄) / s) :
    move 4 ({1, r, s} : Finset ℝ) (1 / 4) = ((A : ℝ) + h₄) / s := by
  have hs0 : 0 < s := by linarith
  apply move_eq_of_max (by simp) hs0 hs
  intro d hd hdw
  rcases mem_ds hd with h | h | h <;> rw [h] at hdw ⊢
  · exact absurd hdw (not_inWay_of_clear one_clear_bound)
  · rcases hrc with hc | ⟨B, hB, hle⟩
    · exact absurd hdw (not_inWay_of_clear hc)
    · rw [nextOpening_eq (by linarith) hB]; exact hle
  · rw [nextOpening_eq hs0 hs]

/-- The first move when `r` sets it. -/
theorem first_r (hr : 1 < r) (hrs : r < s) {B : ℤ} (hrw : |r * (1 / 4) - B| < h₄)
    (hsc : h₄ ≤ circDist (s * (1 / 4)) ∨
      ∃ A : ℤ, |s * (1 / 4) - A| < h₄ ∧ ((A : ℝ) + h₄) / s ≤ ((B : ℝ) + h₄) / r) :
    move 4 ({1, r, s} : Finset ℝ) (1 / 4) = ((B : ℝ) + h₄) / r := by
  have hr0 : 0 < r := by linarith
  apply move_eq_of_max (by simp) hr0 hrw
  intro d hd hdw
  rcases mem_ds hd with h | h | h <;> rw [h] at hdw ⊢
  · exact absurd hdw (not_inWay_of_clear one_clear_bound)
  · rw [nextOpening_eq hr0 hrw]
  · rcases hsc with hc | ⟨A, hA, hle⟩
    · exact absurd hdw (not_inWay_of_clear hc)
    · rw [nextOpening_eq (by linarith) hA]; exact hle

/-- **Row `−`.** -/
theorem row_none (hr0 : h₄ ≤ circDist (r * (1 / 4))) (hs0 : h₄ ≤ circDist (s * (1 / 4))) :
    move 4 ({1, r, s} : Finset ℝ) (1 / 4) = 1 / 4 :=
  move_eq_self_of_lonely (lonely_ds one_clear_bound hr0 hs0)

/-- **Row `s`.** -/
theorem row_s (hr : 1 < r) (hrs : r < s) {A : ℤ} (hs : |s * (1 / 4) - A| < h₄)
    (hrc : h₄ ≤ circDist (r * (1 / 4)) ∨
      ∃ B : ℤ, |r * (1 / 4) - B| < h₄ ∧ ((B : ℝ) + h₄) / r ≤ ((A : ℝ) + h₄) / s)
    (hr1 : h₄ ≤ circDist (r * (((A : ℝ) + h₄) / s))) :
    move 4 ({1, r, s} : Finset ℝ) (1 / 4) = ((A : ℝ) + h₄) / s ∧
    move 4 ({1, r, s} : Finset ℝ) (((A : ℝ) + h₄) / s) = ((A : ℝ) + h₄) / s := by
  have hs0 : 0 < s := by linarith
  obtain ⟨-, h1, h2⟩ := first_lap (by linarith) hs
  refine ⟨first_s hr hrs hs hrc, move_eq_self_of_lonely (lonely_ds ?_ hr1 ?_)⟩
  · exact one_clear_at hs0 h1.le (by linarith)
  · exact opening_clear (isOpening_of_eq hs0 rfl)

/-- **Row `sr`.** -/
theorem row_sr (hr : 1 < r) (hrs : r < s) {A B : ℤ} (hs : |s * (1 / 4) - A| < h₄)
    (hrc : h₄ ≤ circDist (r * (1 / 4)) ∨
      ∃ B₀ : ℤ, |r * (1 / 4) - B₀| < h₄ ∧ ((B₀ : ℝ) + h₄) / r ≤ ((A : ℝ) + h₄) / s)
    (hr1 : |r * (((A : ℝ) + h₄) / s) - B| < h₄)
    (hs2 : h₄ ≤ circDist (s * (((B : ℝ) + h₄) / r))) :
    move 4 ({1, r, s} : Finset ℝ) (1 / 4) = ((A : ℝ) + h₄) / s ∧
    move 4 ({1, r, s} : Finset ℝ) (((A : ℝ) + h₄) / s) = ((B : ℝ) + h₄) / r ∧
    move 4 ({1, r, s} : Finset ℝ) (((B : ℝ) + h₄) / r) = ((B : ℝ) + h₄) / r := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨hA, h1, h2⟩ := first_lap (by linarith) hs
  obtain ⟨-, h3, h4⟩ := second_lap (by linarith) hr.le hA hr1
  refine ⟨first_s hr hrs hs hrc, ?_, ?_⟩
  · apply move_eq_of_max (by simp) hr0 hr1
    intro d hd hdw
    rcases mem_ds hd with h | h | h <;> rw [h] at hdw ⊢
    · exact absurd hdw (not_inWay_of_clear (one_clear_at hs0 h1.le (by linarith)))
    · rw [nextOpening_eq hr0 hr1]
    · exact absurd hdw (not_inWay_at_own_opening hs0 A)
  · apply move_eq_self_of_lonely (lonely_ds ?_ ?_ hs2)
    · exact one_clear_at hr0 h3.le h4.le
    · exact opening_clear (isOpening_of_eq hr0 rfl)

/-- **Row `srs`.** -/
theorem row_srs (hr : 1 < r) (hrs : r < s) {A B C : ℤ} (hs : |s * (1 / 4) - A| < h₄)
    (hrc : h₄ ≤ circDist (r * (1 / 4)) ∨
      ∃ B₀ : ℤ, |r * (1 / 4) - B₀| < h₄ ∧ ((B₀ : ℝ) + h₄) / r ≤ ((A : ℝ) + h₄) / s)
    (hr1 : |r * (((A : ℝ) + h₄) / s) - B| < h₄)
    (hs2 : |s * (((B : ℝ) + h₄) / r) - C| < h₄) :
    move 4 ({1, r, s} : Finset ℝ) (1 / 4) = ((A : ℝ) + h₄) / s ∧
    move 4 ({1, r, s} : Finset ℝ) (((A : ℝ) + h₄) / s) = ((B : ℝ) + h₄) / r ∧
    move 4 ({1, r, s} : Finset ℝ) (((B : ℝ) + h₄) / r) = ((C : ℝ) + h₄) / s ∧
    move 4 ({1, r, s} : Finset ℝ) (((C : ℝ) + h₄) / s) = ((C : ℝ) + h₄) / s := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨hA, h1, h2⟩ := first_lap (by linarith) hs
  obtain ⟨hBR, h3, h4⟩ := second_lap (by linarith) hr.le hA hr1
  have hCR : |s * ((4 * B + 1) / r) - 4 * C| < 1 := by
    have := toR hs2; rwa [four_opening hr0] at this
  have hb : |(4 * A + 1) * r / s - 4 * B| < 1 := by
    have e : r * ((4 * (A : ℝ) + 1) / s) = (4 * A + 1) * r / s := by ring
    rw [← e]; exact hBR
  have hc : |(4 * B + 1) * s / r - 4 * C| < 1 := by
    have e : s * ((4 * (B : ℝ) + 1) / r) = (4 * B + 1) * s / r := by ring
    rw [← e]; exact hCR
  obtain ⟨-, h6⟩ := slow_window_srs hr.le hrs (by rwa [mul_one] at hA) hb hc
  have hsR2 : 1 ≤ s * ((4 * B + 1) / r) := by nlinarith
  obtain ⟨-, h5, -⟩ := slow_coord_step hs0 hsR2 hCR
  have h2' : move 4 ({1, r, s} : Finset ℝ) (((A : ℝ) + h₄) / s) = ((B : ℝ) + h₄) / r := by
    apply move_eq_of_max (by simp) hr0 hr1
    intro d hd hdw
    rcases mem_ds hd with h | h | h <;> rw [h] at hdw ⊢
    · exact absurd hdw (not_inWay_of_clear (one_clear_at hs0 h1.le (by linarith)))
    · rw [nextOpening_eq hr0 hr1]
    · exact absurd hdw (not_inWay_at_own_opening hs0 A)
  refine ⟨first_s hr hrs hs hrc, h2', ?_, ?_⟩
  · apply move_eq_of_max (by simp) hs0 hs2
    intro d hd hdw
    rcases mem_ds hd with h | h | h <;> rw [h] at hdw ⊢
    · exact absurd hdw (not_inWay_of_clear (one_clear_at hr0 h3.le h4.le))
    · exact absurd hdw (not_inWay_at_own_opening hr0 B)
    · rw [nextOpening_eq hs0 hs2]
  · apply move_eq_self_of_lonely (lonely_ds ?_ ?_ ?_)
    · exact one_clear_at hs0 (by linarith) h6.le
    · have hP : r * (((B : ℝ) + h₄) / r) = B + h₄ := opening_mul hr0 B
      exact slower_clear_after_faster_exit le_rfl hr0 hrs.le hP hs2
    · exact opening_clear (isOpening_of_eq hs0 rfl)

/-- **Row `r`.** -/
theorem row_r (hr : 1 < r) (hrs : r < s) {B : ℤ} (hrw : |r * (1 / 4) - B| < h₄)
    (hsc : h₄ ≤ circDist (s * (1 / 4)) ∨
      ∃ A : ℤ, |s * (1 / 4) - A| < h₄ ∧ ((A : ℝ) + h₄) / s ≤ ((B : ℝ) + h₄) / r)
    (hs1 : h₄ ≤ circDist (s * (((B : ℝ) + h₄) / r))) :
    move 4 ({1, r, s} : Finset ℝ) (1 / 4) = ((B : ℝ) + h₄) / r ∧
    move 4 ({1, r, s} : Finset ℝ) (((B : ℝ) + h₄) / r) = ((B : ℝ) + h₄) / r := by
  have hr0 : 0 < r := by linarith
  obtain ⟨-, h1, h2⟩ := first_lap hr.le hrw
  refine ⟨first_r hr hrs hrw hsc, move_eq_self_of_lonely (lonely_ds ?_ ?_ hs1)⟩
  · exact one_clear_at hr0 h1.le (by linarith)
  · exact opening_clear (isOpening_of_eq hr0 rfl)

/-- **Row `rs`.** -/
theorem row_rs (hr : 1 < r) (hrs : r < s) {B C : ℤ} (hrw : |r * (1 / 4) - B| < h₄)
    (hsc : h₄ ≤ circDist (s * (1 / 4)) ∨
      ∃ A : ℤ, |s * (1 / 4) - A| < h₄ ∧ ((A : ℝ) + h₄) / s ≤ ((B : ℝ) + h₄) / r)
    (hs1 : |s * (((B : ℝ) + h₄) / r) - C| < h₄) :
    move 4 ({1, r, s} : Finset ℝ) (1 / 4) = ((B : ℝ) + h₄) / r ∧
    move 4 ({1, r, s} : Finset ℝ) (((B : ℝ) + h₄) / r) = ((C : ℝ) + h₄) / s ∧
    move 4 ({1, r, s} : Finset ℝ) (((C : ℝ) + h₄) / s) = ((C : ℝ) + h₄) / s := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨hB, h1, h2⟩ := first_lap hr.le hrw
  obtain ⟨-, h3, h4⟩ := second_lap hr.le (by linarith) hB hs1
  refine ⟨first_r hr hrs hrw hsc, ?_, ?_⟩
  · apply move_eq_of_max (by simp) hs0 hs1
    intro d hd hdw
    rcases mem_ds hd with h | h | h <;> rw [h] at hdw ⊢
    · exact absurd hdw (not_inWay_of_clear (one_clear_at hr0 h1.le (by linarith)))
    · exact absurd hdw (not_inWay_at_own_opening hr0 B)
    · rw [nextOpening_eq hs0 hs1]
  · have hP : r * (((B : ℝ) + h₄) / r) = B + h₄ := opening_mul hr0 B
    apply move_eq_self_of_lonely
    exact faster_after_slower_lands (pos_ds hr hrs) card_ds (by simp) (by simp) (by simp)
      (by linarith) (by linarith) hrs hP hs1 (one_clear_at hs0 h3.le h4.le)

end

end LRC.SpecN.OrderFourRegions
