import LonelyRunner.LRC.Spec.OrderFivePlaceN

/-!
# Order five: the slow window, the per-move factor, and stopping at a given place

2026-12-12.  Companion to `docs/n8/lower/ORDER5_DISPLACEMENT_v2.md` §6.

Readings in units of the slowest one: every reading is `≥ 1` and the cascade starts at `t = 1/5`
(`R = 5t = 1`).

* `move_lt_three_halves` — while `t ≥ 1/5`, one move multiplies `t` by less than `3/2`.
* `iterate_le_pow` — the `m`-th iterate from `1/5` is at most `(3/2)^m / 5`.
* `third_iterate_lt` — the third iterate from `1/5` has `R = 5t < 27/8`; when it is fixed (a word
  of at most three letters) the landing is inside the slow window.
* `lands_at_place_five` — **stopping, given a place**: if the subject is lonely at some `s ≥ 1/5`,
  the cascade from `1/5` reaches a fixed iterate, it is lonely, and it is at or before every lonely
  instant at or after `1/5`.  This uses `exists_fixed_of_capped` and `iterate_le_of_lonely`, not
  `existenceAtN_five`.
* `window_of_place` — the same landing is below `4/5` (`R < 4`) when the place `s` is.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderFiveWindow

open ConstructionN MomentIterationN TerminationFour ChainBounds

theorem h5_eq : ((5 : ℕ) : ℝ)⁻¹ = 1 / 5 := by norm_num

/-- **One move multiplies `t` by less than `3/2`** once `t ≥ 1/5`, for readings `≥ 1`. -/
theorem move_lt_three_halves {ds : Finset ℝ} (hge : ∀ d ∈ ds, 1 ≤ d) {t : ℝ} (ht : 1 / 5 ≤ t) :
    move 5 ds t < 3 / 2 * t := by
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => lt_of_lt_of_le one_pos (hge d hd)
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  rcases step_cases (n := 5) hpos t with e | ⟨x, hx, k, hk, e⟩
  · rw [e]; linarith
  · rw [e]
    have hx1 := hge x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
    rw [h5_eq] at hk ⊢
    have hxt : 1 / 5 ≤ x * t := by nlinarith
    have hlo := (abs_lt.mp hk).1
    have hhi := (abs_lt.mp hk).2
    have hk1 : (1 : ℝ) ≤ k := by
      have : (0 : ℝ) < k := by linarith
      have : (0 : ℤ) < k := by exact_mod_cast this
      exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    rw [div_lt_iff₀ hx0]
    nlinarith

theorem iterate_le_pow {ds : Finset ℝ} (hge : ∀ d ∈ ds, 1 ≤ d) :
    ∀ m : ℕ, (move 5 ds)^[m] (1 / 5) ≤ (3 / 2) ^ m * (1 / 5) := by
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => lt_of_lt_of_le one_pos (hge d hd)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hb : (1 : ℝ) / 5 ≤ (move 5 ds)^[m] (1 / 5) := iterate_ge (n := 5) ds _ m
    have := move_lt_three_halves hge hb
    rw [pow_succ]
    nlinarith

/-- **Words of at most three letters land inside the slow window**: the third iterate from `1/5`
is below `27/40` (`R < 27/8`).  If it is fixed, that is the landing. -/
theorem third_iterate_lt {ds : Finset ℝ} (hge : ∀ d ∈ ds, 1 ≤ d) :
    (move 5 ds)^[3] (1 / 5) < 27 / 40 := by
  have h2 := iterate_le_pow hge 2
  have hb : (1 : ℝ) / 5 ≤ (move 5 ds)^[2] (1 / 5) := iterate_ge (n := 5) ds _ 2
  have h3 := move_lt_three_halves hge hb
  have e : (move 5 ds)^[3] (1 / 5) = move 5 ds ((move 5 ds)^[2] (1 / 5)) :=
    Function.iterate_succ_apply' _ 2 _
  rw [e]
  have h9 : ((3 : ℝ) / 2) ^ 2 * (1 / 5) = 9 / 20 := by norm_num
  rw [h9] at h2
  linarith

/-- **Stopping at a given place.** -/
theorem lands_at_place_five {ds : Finset ℝ} (hge : ∀ d ∈ ds, 1 ≤ d) {s : ℝ} (hs : 1 / 5 ≤ s)
    (hl : Lonely 5 ds s) :
    ∃ N : ℕ, move 5 ds ((move 5 ds)^[N] (1 / 5)) = (move 5 ds)^[N] (1 / 5) ∧
      Lonely 5 ds ((move 5 ds)^[N] (1 / 5)) ∧
      ∀ s', 1 / 5 ≤ s' → Lonely 5 ds s' → (move 5 ds)^[N] (1 / 5) ≤ s' := by
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => lt_of_lt_of_le one_pos (hge d hd)
  obtain ⟨N, hN⟩ := exists_fixed_of_capped (n := 5) hpos (by norm_num : (0 : ℝ) < 1 / 5)
    (iterate_le_of_lonely hpos hl hs)
  exact ⟨N, hN, lonely_of_fixed hpos hN, fun s' hs' hl' => iterate_le_of_lonely hpos hl' hs' N⟩

/-- **The slow window from a place.**  If the subject is lonely at some `s ∈ [1/5, 4/5)`, the
cascade's landing is in `[1/5, 4/5)`, so the slowest reading never sets a move. -/
theorem window_of_place {ds : Finset ℝ} (hge : ∀ d ∈ ds, 1 ≤ d) {s : ℝ} (hs : 1 / 5 ≤ s)
    (hs4 : s < 4 / 5) (hl : Lonely 5 ds s) :
    ∃ N : ℕ, move 5 ds ((move 5 ds)^[N] (1 / 5)) = (move 5 ds)^[N] (1 / 5) ∧
      Lonely 5 ds ((move 5 ds)^[N] (1 / 5)) ∧ (move 5 ds)^[N] (1 / 5) < 4 / 5 := by
  obtain ⟨N, hfix, hlon, hleast⟩ := lands_at_place_five hge hs hl
  exact ⟨N, hfix, hlon, lt_of_le_of_lt (hleast s hs hl) hs4⟩

end LRC.SpecN.OrderFiveWindow
