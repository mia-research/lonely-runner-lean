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

At order four this is the step that makes a faster reading's move after a slower reading's
terminal for the slower one, which gives the word set `{−, s, r, rs, sr, srs}` (derived in the note;
the slow reading's window is `TerminationFour.four_stops_within_three_moves`).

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

end LRC.SpecN.OrderFourWords
