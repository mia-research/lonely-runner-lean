import LonelyRunner.LRC.Spec.OrderFiveCertAN
import LonelyRunner.LRC.Spec.OrderFiveCertBN
import LonelyRunner.LRC.Spec.DoorsN

/-!
# Order five, first window: every subject has a clear instant `R ∈ [1, 4)` (native)

2026-12-13.  Log E1064; plan `docs/n8/lower/ORDER5_LEAN_PLAN_v1.md`.

* `first_window_sorted` — for `1 ≤ b ≤ c ≤ d` there is `R ∈ [1, 4)` with `{1, b, c, d}` lonely at
  `R/5`.  Dispatch: `2b ≤ c` with `8/3 ≤ b` or `12 ≤ c` → `separated`; otherwise `2b ≤ c` →
  certificate tree `certB`; `c ≤ 2b`, `40 ≤ b` → `high_speed`; otherwise → certificate tree `certA`.
* `first_window` — readings `≥ 1` in any order, and any finite set of at most three of them
  together with `1`.
* `cascade_lands_first_window` — for readings `≥ 1` containing `1`, at most four, the cascade from
  `R = 1` (`t = 1/5`) reaches a lonely fixed point below `R = 4` (`t = 4/5`).
* `existenceAtN_five_native` — `ExistenceAtN 5`, by scaling with the least reading.
* `lonelyRunnerAtN_five_native` — `LonelyRunnerAtN 5` (every injective arrangement, every subject),
  through the generic bridge `lonelyRunnerAtN_of_existence`.

The proof does not use `existenceAtN_five`, `existenceAtN_four`, `five_first_isolation` or
`target_forms_agree`; the dependency closure is checked in
`experiments/n8/lower/order5_lean/order5_native_depclosure_v1.out`.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderFiveNative

open ConstructionN MomentIterationN OrderFiveWindow OrderFiveFirstWindow OrderFiveCells

/-- Loneliness passes to subsets. -/
theorem lonely_mono {ds ds' : Finset ℝ} {s : ℝ} (h : Lonely 5 ds s) (hsub : ds' ⊆ ds) :
    Lonely 5 ds' s := fun x hx => h x (hsub hx)

/-- Readings in reciprocal form. -/
theorem recip_set (b c d : ℝ) :
    ({1, (b⁻¹)⁻¹, (c⁻¹)⁻¹, (d⁻¹)⁻¹} : Finset ℝ) = {1, b, c, d} := by
  simp only [inv_inv]

/-- **First window, sorted readings.**  For `1 ≤ b ≤ c ≤ d` some `R ∈ [1, 4)` makes
`{1, b, c, d}` lonely at `R/5`. -/
theorem first_window_sorted {b c d : ℝ} (hb : 1 ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hx : 0 < b⁻¹ := inv_pos.mpr hb0
  have hy : 0 < c⁻¹ := inv_pos.mpr hc0
  have hz : 0 < d⁻¹ := inv_pos.mpr hd0
  have x1 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have yx : c⁻¹ ≤ b⁻¹ := inv_anti₀ hb0 hbc
  have zy : d⁻¹ ≤ c⁻¹ := inv_anti₀ hc0 hcd
  by_cases hsep : 2 * b ≤ c
  · by_cases h : 8 / 3 ≤ b ∨ 12 ≤ c
    · exact separated hb hsep hcd h
    · simp only [not_or, not_le] at h
      obtain ⟨h1, h2⟩ := h
      have := certB b⁻¹ c⁻¹ d⁻¹ hx hy hz x1
        (by rw [← div_eq_mul_inv, le_div_iff₀ hb0]; linarith)
        (by rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hc0 hb0]; linarith)
        (by rw [← div_eq_mul_inv, le_div_iff₀ hc0]; linarith) zy
      rwa [recip_set] at this
  · have hsep := not_le.mp hsep
    by_cases h40 : 40 ≤ b
    · exact high_speed h40 hbc hsep.le hcd
    · have h40 := not_le.mp h40
      have := certA b⁻¹ c⁻¹ d⁻¹ hx hy hz x1
        (by rw [← div_eq_mul_inv, le_div_iff₀ hb0]; linarith) yx
        (by rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hb0 hc0]; linarith) zy
      rwa [recip_set] at this

/-- **First window, three readings `≥ 1` in any order.** -/
theorem first_window3 {b c d : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
  have key : ∀ p q r : ℝ, 1 ≤ p → p ≤ q → q ≤ r →
      ({1, p, q, r} : Finset ℝ) = {1, b, c, d} →
      ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, b, c, d} (R / 5) := by
    intro p q r hp hpq hqr he
    rw [← he]; exact first_window_sorted hp hpq hqr
  have e : ∀ p q r : ℝ, ({1, p, q, r} : Finset ℝ) = {1, b, c, d} ↔
      ∀ x, x = 1 ∨ x = p ∨ x = q ∨ x = r ↔ x = 1 ∨ x = b ∨ x = c ∨ x = d := by
    intro p q r; simp [Finset.ext_iff]
  rcases le_total b c with h1 | h1 <;> rcases le_total c d with h2 | h2 <;>
    rcases le_total b d with h3 | h3
  · exact key b c d hb h1 h2 ((e _ _ _).2 (fun x => by tauto))
  · exact key b c d hb h1 h2 ((e _ _ _).2 (fun x => by tauto))
  · exact key b d c hb h3 h2 ((e _ _ _).2 (fun x => by tauto))
  · exact key d b c hd h3 h1 ((e _ _ _).2 (fun x => by tauto))
  · exact key c b d hc h1 h3 ((e _ _ _).2 (fun x => by tauto))
  · exact key c d b hc h2 h3 ((e _ _ _).2 (fun x => by tauto))
  · exact key d c b hd h2 h1 ((e _ _ _).2 (fun x => by tauto))
  · exact key d c b hd h2 h1 ((e _ _ _).2 (fun x => by tauto))

/-- **First window, a finite set.**  At most three readings `≥ 1`, together with `1`. -/
theorem first_window {S : Finset ℝ} (hS : ∀ x ∈ S, 1 ≤ x) (hcard : S.card ≤ 3) :
    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 (insert 1 S) (R / 5) := by
  have hl : S.toList.length ≤ 3 := by rw [Finset.length_toList]; exact hcard
  have mem : ∀ x, x ∈ S ↔ x ∈ S.toList := fun x => Finset.mem_toList.symm
  obtain ⟨b, c, d, hb, hc, hd, hsub⟩ : ∃ b c d : ℝ, 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧
      ∀ x ∈ S, x = b ∨ x = c ∨ x = d := by
    match hL : S.toList, hl with
    | [], _ =>
      exact ⟨1, 1, 1, le_rfl, le_rfl, le_rfl, fun x hx => by
        have := (mem x).1 hx; rw [hL] at this; simp at this⟩
    | [a], _ =>
      have ha : 1 ≤ a := hS a ((mem a).2 (by rw [hL]; simp))
      exact ⟨a, a, a, ha, ha, ha, fun x hx => by
        have := (mem x).1 hx; rw [hL] at this; simp at this; exact Or.inl this⟩
    | [a, a'], _ =>
      have ha : 1 ≤ a := hS a ((mem a).2 (by rw [hL]; simp))
      have ha' : 1 ≤ a' := hS a' ((mem a').2 (by rw [hL]; simp))
      exact ⟨a, a', a', ha, ha', ha', fun x hx => by
        have := (mem x).1 hx; rw [hL] at this; simp at this; tauto⟩
    | [a, a', a''], _ =>
      have ha : 1 ≤ a := hS a ((mem a).2 (by rw [hL]; simp))
      have ha' : 1 ≤ a' := hS a' ((mem a').2 (by rw [hL]; simp))
      have ha'' : 1 ≤ a'' := hS a'' ((mem a'').2 (by rw [hL]; simp))
      exact ⟨a, a', a'', ha, ha', ha'', fun x hx => by
        have := (mem x).1 hx; rw [hL] at this; simp at this; tauto⟩
    | _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega
  obtain ⟨R, hR1, hR4, hl⟩ := first_window3 hb hc hd
  refine ⟨R, hR1, hR4, lonely_mono hl ?_⟩
  intro x hx
  rw [Finset.mem_insert] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (hsub x hx)

/-- **The cascade lands in the first window.**  For readings `≥ 1` that include `1`, at most four
of them, the cascade from `t = 1/5` (`R = 1`) reaches a lonely fixed point below `t = 4/5`
(`R = 4`). -/
theorem cascade_lands_first_window {ds : Finset ℝ} (hge : ∀ d ∈ ds, 1 ≤ d) (h1 : (1 : ℝ) ∈ ds)
    (hcard : ds.card ≤ 4) :
    ∃ N : ℕ, move 5 ds ((move 5 ds)^[N] (1 / 5)) = (move 5 ds)^[N] (1 / 5) ∧
      Lonely 5 ds ((move 5 ds)^[N] (1 / 5)) ∧ (move 5 ds)^[N] (1 / 5) < 4 / 5 := by
  have hc : (ds.erase 1).card ≤ 3 := by
    rw [Finset.card_erase_of_mem h1]; omega
  obtain ⟨R, hR1, hR4, hl⟩ := first_window (fun x hx => hge x (Finset.mem_of_mem_erase hx)) hc
  rw [Finset.insert_erase h1] at hl
  exact first_window_landing hge hR1 hR4 hl

/-- **`ExistenceAtN 5`, native.**  Every set of at most four positive readings is lonely at some
positive time: scale by the least reading and use `first_window`. -/
theorem existenceAtN_five_native : ExistenceAtN 5 := by
  intro ds hpos hcard
  rcases Finset.eq_empty_or_nonempty ds with rfl | hne
  · exact ⟨1, by norm_num, fun d hd => by simp at hd⟩
  obtain ⟨m, hm, hmin⟩ := ds.exists_min_image id hne
  have hm0 : 0 < m := hpos m hm
  set T := ds.image (fun d => d / m) with hT
  have hT1 : (1 : ℝ) ∈ T := Finset.mem_image.2 ⟨m, hm, div_self hm0.ne'⟩
  have hTge : ∀ x ∈ T, 1 ≤ x := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
    rw [le_div_iff₀ hm0, one_mul]; exact hmin d hd
  have hTc : (T.erase 1).card ≤ 3 := by
    have : T.card ≤ ds.card := Finset.card_image_le
    rw [Finset.card_erase_of_mem hT1]; simp only [Nat.reduceSub] at hcard; omega
  obtain ⟨R, hR1, _, hl⟩ := first_window (fun x hx => hTge x (Finset.mem_of_mem_erase hx)) hTc
  rw [Finset.insert_erase hT1] at hl
  refine ⟨R / (5 * m), by positivity, fun d hd => ?_⟩
  have := hl (d / m) (Finset.mem_image.2 ⟨d, hd, rfl⟩)
  have e : d / m * (R / 5) = d * (R / (5 * m)) := by field_simp
  rwa [e] at this

/-- **The lonely-runner statement at five runners, native.**  Every injective arrangement of five
real speeds and every subject: some positive time puts the subject at distance `≥ 1/5` from every
other runner (the generic bridge `lonelyRunnerAtN_of_existence` applied to
`existenceAtN_five_native`). -/
theorem lonelyRunnerAtN_five_native : LonelyRunnerAtN 5 :=
  lonelyRunnerAtN_of_existence existenceAtN_five_native

end LRC.SpecN.OrderFiveNative
