import LonelyRunner.LRC.Spec.OrderSixLiftN

/-!
# Order six: the slow-end cone `1 ≤ b ≤ 25/24`

2026-12-13.  Order-six programme (`docs/n8/lower/ORDER6_PLAN_v1.md`).  From a colleague note relayed by the
owner (2026-12-13, "multi-interval handover", section 3), re-proved here.

Order five (route C, `landed_sorted`) gives `R₅ ∈ [1, 4)` with `{1, c, d, e}` lonely at `R₅/5`: each of those
readings has `5k + 1 ≤ qR₅ ≤ 5k + 4`.  At `S = 6R₅/5` the band rescales to `[6k + 6/5, 6k + 24/5]`, inside the
order-six band.  The omitted reading `b` has `6/5 ≤ bS < (25/24)·(24/5) = 5`, so it is clear in its first band.
Hence `{1, b, c, d, e}` is lonely at `S/6` with `S ∈ [1, 5)`, for every `c ≤ d ≤ e` however large, and the
cascade lands below `5` at the first lonely time (`landed6_of_clear`).

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderSixLift

open ConstructionN MomentIterationN TerminationThree TerminationFour ChainBounds OrderFiveActual

theorem six_slow_end {b c d e : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 25 / 24) (hbc : b ≤ c) (hcd : c ≤ d)
    (hde : d ≤ e) : ∃ R, 1 ≤ R ∧ R < 5 ∧ Lonely 6 {1, b, c, d, e} (R / 6) := by
  obtain ⟨N, _, hl, hlt, _⟩ := landed_sorted (by linarith : (1 : ℝ) ≤ c) hcd hde
  set t := (move 5 ({1, c, d, e} : Finset ℝ))^[N] (1 / 5) with ht
  have ht1 : 1 / 5 ≤ t := iterate_ge _ _ N
  set R₅ := 5 * t with hR₅
  have hR₅1 : 1 ≤ R₅ := by rw [hR₅]; linarith
  have hR₅4 : R₅ < 4 := by rw [hR₅]; linarith
  have hband : ∀ q ∈ ({1, c, d, e} : Finset ℝ),
      ∃ k : ℤ, 5 * (k : ℝ) + 1 ≤ q * R₅ ∧ q * R₅ ≤ 5 * k + 4 := by
    intro q hq
    apply band_of_lonely_five
    have : R₅ / 5 = t := by rw [hR₅]; ring
    rw [this]; exact hl q hq
  refine ⟨6 / 5 * R₅, by linarith, by linarith, ?_⟩
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h | h | h | h
  · obtain ⟨k, k1, k2⟩ := hband 1 (by simp)
    rw [h]; exact clear_six k (by linarith) (by linarith)
  · rw [h]
    exact clear_six 0 (by push_cast; nlinarith) (by push_cast; nlinarith)
  all_goals
    obtain ⟨k, k1, k2⟩ := hband q (by simp [h])
    exact clear_six k (by linarith) (by linarith)

/-- **The cascade's landing in the cone `b ≤ 25/24`.** -/
theorem six_slow_end_landed {b c d e : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 25 / 24) (hbc : b ≤ c)
    (hcd : c ≤ d) (hde : d ≤ e) : Landed6 {1, b, c, d, e} := by
  obtain ⟨R, h1, h5, hl⟩ := six_slow_end hb hb' hbc hcd hde
  exact landed6_of_clear (pos5 hb hbc hcd hde) (by simp) h1 h5 hl

end LRC.SpecN.OrderSixLift
