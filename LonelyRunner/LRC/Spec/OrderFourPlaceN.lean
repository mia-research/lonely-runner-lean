import LonelyRunner.LRC.Spec.OrderFourWordsN
import LonelyRunner.LRC.Spec.DoorsN

/-!
# Order four at arrangement level, and the slow window in view coordinates

2026-12-12.  Companion to `docs/n8/lower/ORDER4_DISPLACEMENT_v3.md`.

**Arrangement level.**
* `ap_global_four` — the AP `s, s+1, s+2, s+3` (any real `s`): every runner is lonely at `t = 1/4`
  and at `t = 3/4`, the two units of `ℤ/4` (`φ(4)` law).
* `arrangement_four` — every injective `v : Fin 4 → ℝ` and every subject `k`: with `a` the least
  reading of `diffSet v k`, the cascade's third iterate `T` from `1/(4a)` is positive, the subject
  is lonely at `T` (`LonelyAt`, the predicate of `LonelyRunnerAtN 4`), at no earlier positive
  instant, and `a·T < 3/4`.
* `arrangement_word_set` — `diffSet v k` meets `word_set`'s hypotheses (positive, at most three),
  so `word_set` gives the chain's word at arrangement level.

**The slow window in view coordinates.**  In units of the slow reading (`m = 1`) and `R = 4mt`, the
slow reading's coordinate in the view through a setter `x` at lap `k` is `(4k+1)/x`, the landing's
`R`.  It is clear iff that coordinate lies in `[1, 3]` mod 4; along these chains it starts at `1`
and stays below `3`, so mod 4 is not needed there.
* `slow_coord_step` — one move multiplies the coordinate by less than `5/3`, because an in-way
  reading at lap `k ≥ 1` exits at `(4k+1)/x < R·(4k+1)/(4k−1) ≤ 5R/3`.
* `slow_window_two` — after at most two moves from `R = 1` the coordinate is below `25/9 < 3`.
* `slow_window_srs` — for the word `srs` (laps `a, b, c`): `c ≤ 3a − 1`, so `(4c+1)/s < 3`.  The
  round trip of `s` through `r`'s view multiplies `s`'s own coordinate by less than `5/3`, `c` is an
  integer, and `s > 4a − 1`.  Equality would need `a = 1`, `c = 2`, `s → 3`: the AP end subject,
  whose landing `9/s` tends to the AP's `u = 3` instant `R = 3`.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderFourPlace

open ConstructionN MomentIterationN TerminationThree TerminationFour LRC.SpecN
open LRC.SpecN.OrderFourWords

/-! ## The AP's global isolation -/

theorem clear_of_int_not_dvd4 (z : ℤ) (h : z % 4 ≠ 0) :
    ((4 : ℕ) : ℝ)⁻¹ ≤ circDist ((z : ℝ) / 4) := by
  have hz : z = 4 * (z / 4) + z % 4 := (Int.mul_ediv_add_emod z 4).symm
  have hr0 : 0 ≤ z % 4 := Int.emod_nonneg z (by norm_num)
  have hr4 : z % 4 < 4 := Int.emod_lt_of_pos z (by norm_num)
  have hr : z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  have hzr : (z : ℝ) = 4 * ((z / 4 : ℤ) : ℝ) + ((z % 4 : ℤ) : ℝ) := by exact_mod_cast hz
  have h4 : ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
  apply clear_of_between_n (by norm_num) (z / 4)
  · rw [h4]; rcases hr with h1 | h1 | h1 <;> rw [hzr, h1] <;> push_cast <;> linarith
  · rw [h4]; rcases hr with h1 | h1 | h1 <;> rw [hzr, h1] <;> push_cast <;> linarith

/-- **The AP's global isolation at order four (`φ(4)` law).** -/
theorem ap_global_four (s : ℝ) (u : ℤ) (hu : u = 1 ∨ u = 3) (i j : Fin 4) (hij : i ≠ j) :
    ((4 : ℕ) : ℝ)⁻¹ ≤
      circDist ((s + (i : ℕ)) * ((u : ℝ) / 4) - (s + (j : ℕ)) * ((u : ℝ) / 4)) := by
  have e : (s + (i : ℕ)) * ((u : ℝ) / 4) - (s + (j : ℕ)) * ((u : ℝ) / 4)
      = ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * u : ℤ) / 4 := by push_cast; ring
  rw [e]
  apply clear_of_int_not_dvd4
  fin_cases i <;> fin_cases j <;> simp at hij <;> rcases hu with rfl | rfl <;> decide

/-! ## Arrangement level -/

theorem card_diffSet_four (v : Fin 4 → ℝ) (k : Fin 4) : (diffSet v k).card ≤ 3 :=
  le_trans (diffSet_card_le k) (by norm_num)

/-- **Order four at arrangement level.**  The cascade's landing is the subject's first lonely
instant, and the slow reading reads less than `3/4` there. -/
theorem arrangement_four {v : Fin 4 → ℝ} (hv : Function.Injective v) (k : Fin 4) :
    ∃ a ∈ diffSet v k, (∀ d ∈ diffSet v k, a ≤ d) ∧
      0 < (move 4 (diffSet v k))^[3] (1 / ((4 : ℕ) * a)) ∧
      LonelyAt v k ((move 4 (diffSet v k))^[3] (1 / ((4 : ℕ) * a))) ∧
      (∀ s, 0 < s → LonelyAt v k s → (move 4 (diffSet v k))^[3] (1 / ((4 : ℕ) * a)) ≤ s) ∧
      a * (move 4 (diffSet v k))^[3] (1 / ((4 : ℕ) * a)) < 3 / 4 := by
  classical
  have hpos := diffSet_pos hv k
  obtain ⟨a, ha, hmin⟩ := (diffSet v k).exists_min_image id (diffSet_nonempty v k)
  have ha0 := hpos a ha
  obtain ⟨hl, hleast, hlt⟩ :=
    four_first_isolation hpos (card_diffSet_four v k) ha (fun d hd => hmin d hd)
  refine ⟨a, ha, fun d hd => hmin d hd, ?_, lonelyAt_iff_lonely_diffSet.mpr hl,
    fun s hs hls => hleast s hs (lonelyAt_iff_lonely_diffSet.mp hls), hlt⟩
  have hb : (0 : ℝ) < 1 / ((4 : ℕ) * a) := by positivity
  exact lt_of_lt_of_le hb (iterate_ge (n := 4) _ _ 3)

/-- **The word set at arrangement level**: `diffSet v k` meets `word_set`'s hypotheses, so
`word_set (arrangement_word_set hv k).1 (arrangement_word_set hv k).2 ha hmin` is the chain's word
for subject `k`. -/
theorem arrangement_word_set {v : Fin 4 → ℝ} (hv : Function.Injective v) (k : Fin 4) :
    (∀ d ∈ diffSet v k, 0 < d) ∧ (diffSet v k).card ≤ 3 :=
  ⟨diffSet_pos hv k, card_diffSet_four v k⟩

/-! ## The slow window in view coordinates -/

/-- **One move multiplies the slow coordinate by less than `5/3`.** -/
theorem slow_coord_step {x R : ℝ} {k : ℤ} (hx : 0 < x) (hxR : 1 ≤ x * R)
    (hin : |x * R - 4 * k| < 1) :
    1 ≤ k ∧ R < (4 * k + 1) / x ∧ (4 * k + 1) / x < 5 / 3 * R := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hin
  have hk : 1 ≤ k := by
    have : (0 : ℝ) < k := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast this
    omega
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨hk, ?_, ?_⟩
  · rw [lt_div_iff₀ hx]; linarith
  · rw [div_lt_iff₀ hx]; nlinarith

/-- **Two moves from the bound stay inside the slow window.** -/
theorem slow_window_two {x y : ℝ} {k₁ k₂ : ℤ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (h1 : |x * 1 - 4 * k₁| < 1) (h2 : |y * ((4 * k₁ + 1) / x) - 4 * k₂| < 1) :
    1 < (4 * k₂ + 1) / y ∧ (4 * k₂ + 1) / y < 25 / 9 ∧ (4 * k₂ + 1) / y < 3 := by
  obtain ⟨-, hR1lo, hR1hi⟩ := slow_coord_step (by linarith) (by linarith) h1
  have hR10 : 0 < (4 * (k₁ : ℝ) + 1) / x := by linarith
  have hyR : 1 ≤ y * ((4 * k₁ + 1) / x) := by nlinarith
  obtain ⟨-, hR2lo, hR2hi⟩ := slow_coord_step (by linarith) hyR h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **The word `srs` stays inside the slow window.**  Laps `a, b, c` of `s`, `r`, `s`. -/
theorem slow_window_srs {r s : ℝ} {a b c : ℤ} (hr : 1 ≤ r) (hrs : r < s)
    (ha : |s - 4 * a| < 1) (hb : |(4 * a + 1) * r / s - 4 * b| < 1)
    (hc : |(4 * b + 1) * s / r - 4 * c| < 1) :
    c ≤ 3 * a - 1 ∧ (4 * c + 1) / s < 3 := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨halo, hahi⟩ := abs_lt.mp ha
  obtain ⟨hblo, hbhi⟩ := abs_lt.mp hb
  obtain ⟨hclo, hchi⟩ := abs_lt.mp hc
  have ha1 : 1 ≤ a := by
    have : (0 : ℝ) < a := by linarith
    have : (0 : ℤ) < a := by exact_mod_cast this
    omega
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  -- r's coordinate in s's view exceeds 1, so b ≥ 1
  have hu1 : 1 < (4 * a + 1) * r / s := by
    rw [lt_div_iff₀ hs0]; nlinarith
  have hb1 : 1 ≤ b := by
    have : (0 : ℝ) < b := by linarith
    have : (0 : ℤ) < b := by exact_mod_cast this
    omega
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  -- (4a+1) r > (4b−1) s
  have hk1 : (4 * (b : ℝ) - 1) * s < (4 * a + 1) * r := by
    have := (lt_div_iff₀ hs0).mp (show 4 * (b : ℝ) - 1 < (4 * a + 1) * r / s by linarith)
    linarith
  -- s's coordinate in r's view: below 5(4a+1)/3
  have hw : (4 * (b : ℝ) + 1) * s / r < 5 * (4 * a + 1) / 3 := by
    rw [div_lt_iff₀ hr0]; nlinarith
  have hc3 : 3 * c < 5 * a + 2 := by
    have : (3 : ℝ) * c < 5 * a + 2 := by linarith
    exact_mod_cast this
  have hcle : c ≤ 3 * a - 1 := by omega
  refine ⟨hcle, ?_⟩
  have hcler : (c : ℝ) ≤ 3 * a - 1 := by exact_mod_cast hcle
  rw [div_lt_iff₀ hs0]; linarith

end LRC.SpecN.OrderFourPlace
