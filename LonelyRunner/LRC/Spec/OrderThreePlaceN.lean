import LonelyRunner.LRC.ConstructionN.Band
import LonelyRunner.LRC.Cascade.SmallOrders

/-!
# Order three: where each runner's isolation goes when the AP is displaced

2026-12-12.  Companion to `docs/n8/lower/ORDER3_DISPLACEMENT_v1.md`.

`OrdersThreeFourN.existenceAtN_three` proves order three by the cascade stopping within one move.
This module states the same order in the displacement frame, as places:

* `ap_global_three` — the AP `s, s+1, s+2` (any real `s`): every runner is lonely at `t = u/3` for
  both units `u = 1, 2` of `ℤ/3` (the `φ(3)` law; laps invisible).
* A subject has two readings `m ≤ M` (positive; `ρ = M/m`).  `rho_dichotomy`: either
  `ρ ∈ [3j+1, 3j+2]` for some `j` (outcome A), or `|ρ − 3k| < 1` for some `k` (outcome B).
* `place_A` — outcome A: lonely at `t = 1/(3m)` (the slow reading's class-1 instant), and at no
  earlier `t > 0`.
* `place_B` — outcome B: `k ≥ 1`; lonely at `t = (3k+1)/(3M)` (the fast reading's opening, where it
  reads exactly `k + 1/3`), at no earlier `t > 0`, and the slow reading's coordinate in the view
  through the fast reading, `m(3k+1)/M`, lies strictly between `1` and `2`.
* `cascade_place_A`, `cascade_place_B` — the link to the cascade (`MomentIterationN.move`, threshold
  `1/3`, readings `{m, M}`, started at the bound `1/(3m)`): in A the start is fixed; in B the first
  move lands exactly at `(3k+1)/(3M)` and that instant is fixed.  So the cascade's landing is the
  place, and by `place_A`/`place_B` it is the subject's first lonely instant.
* `subject_iff_pair`, `arrangement_place_A`, `arrangement_place_B` — the reduction from an
  arrangement `v : Fin 3 → ℝ` (injective; the conjecture's form, `LonelyRunnerAtN`) and a subject
  `k` to its two reading sizes `m = min`, `M = max` of `|v i − v k|`, `|v j − v k|`: the subject is
  lonely at `t` iff `LonelyPair m M t`, so the places and their first-instant property hold at
  arrangement level.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.OrderThreePlace

open ConstructionN

/-- Both readings at distance at least `1/3`. -/
def LonelyPair (m M t : ℝ) : Prop := (1 : ℝ) / 3 ≤ circDist (m * t) ∧ (1 : ℝ) / 3 ≤ circDist (M * t)

/-- A point of `[k + 1/3, k + 2/3]` is at distance at least `1/3` from every integer. -/
theorem clear_of_between {x : ℝ} (k : ℤ) (h1 : (k : ℝ) + 1 / 3 ≤ x) (h2 : x ≤ (k : ℝ) + 2 / 3) :
    (1 : ℝ) / 3 ≤ circDist x := by
  have hfl : ⌊x⌋ = k := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have hf : Int.fract x = x - k := by rw [Int.fract, hfl]
  unfold circDist
  rw [hf]
  apply le_min <;> linarith

/-- A point within `1/3` of an integer is at distance less than `1/3`. -/
theorem blocked_of_near {x : ℝ} (k : ℤ) (h : |x - k| < 1 / 3) : circDist x < 1 / 3 :=
  lt_of_le_of_lt (circDist_le_abs_sub_int x k) h

/-- An integer off the multiples of `3`, divided by `3`, is clear. -/
theorem clear_of_int_not_dvd (z : ℤ) (h : z % 3 ≠ 0) : (1 : ℝ) / 3 ≤ circDist ((z : ℝ) / 3) := by
  have hz : z = 3 * (z / 3) + z % 3 := (Int.mul_ediv_add_emod z 3).symm
  have hr0 : 0 ≤ z % 3 := Int.emod_nonneg z (by norm_num)
  have hr3 : z % 3 < 3 := Int.emod_lt_of_pos z (by norm_num)
  have hr : z % 3 = 1 ∨ z % 3 = 2 := by omega
  have hzr : (z : ℝ) = 3 * ((z / 3 : ℤ) : ℝ) + ((z % 3 : ℤ) : ℝ) := by exact_mod_cast hz
  apply clear_of_between (z / 3)
  · rcases hr with h1 | h1 <;> rw [hzr, h1] <;> push_cast <;> linarith
  · rcases hr with h1 | h1 <;> rw [hzr, h1] <;> push_cast <;> linarith

/-- **The AP's global isolation (`φ(3)` law).**  For speeds `s, s+1, s+2`, every runner is at
distance at least `1/3` from every other at `t = 1/3` and at `t = 2/3`. -/
theorem ap_global_three (s : ℝ) (u : ℤ) (hu : u = 1 ∨ u = 2) (i j : Fin 3) (hij : i ≠ j) :
    (1 : ℝ) / 3 ≤ circDist ((s + (i : ℕ)) * ((u : ℝ) / 3) - (s + (j : ℕ)) * ((u : ℝ) / 3)) := by
  have e : (s + (i : ℕ)) * ((u : ℝ) / 3) - (s + (j : ℕ)) * ((u : ℝ) / 3)
      = ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * u : ℤ) / 3 := by push_cast; ring
  rw [e]
  apply clear_of_int_not_dvd
  fin_cases i <;> fin_cases j <;> simp at hij <;> rcases hu with rfl | rfl <;> decide

/-- **The two outcomes.**  Every ratio `ρ` either has `ρ mod 3 ∈ [1, 2]` or lies within `1` of a
multiple of `3`. -/
theorem rho_dichotomy (ρ : ℝ) :
    (∃ j : ℤ, 3 * (j : ℝ) + 1 ≤ ρ ∧ ρ ≤ 3 * (j : ℝ) + 2) ∨ (∃ k : ℤ, |ρ - 3 * (k : ℝ)| < 1) := by
  set k := ⌊(ρ + 1) / 3⌋ with hk
  have h1 := Int.floor_le ((ρ + 1) / 3)
  have h2 := Int.lt_floor_add_one ((ρ + 1) / 3)
  rw [← hk] at h1 h2
  have h1' : 3 * (k : ℝ) - 1 ≤ ρ := by linarith
  have h2' : ρ < 3 * (k : ℝ) + 2 := by linarith
  rcases eq_or_lt_of_le h1' with he | hlt
  · left; exact ⟨k - 1, by push_cast; linarith, by push_cast; linarith⟩
  · rcases lt_or_ge ρ (3 * (k : ℝ) + 1) with h3 | h3
    · right; exact ⟨k, by rw [abs_lt]; constructor <;> linarith⟩
    · left; exact ⟨k, h3, h2'.le⟩

/-- Before the slow reading's class-1 instant, the slow reading is in the way. -/
theorem blocked_before_bound {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (htb : t < 1 / (3 * m)) :
    circDist (m * t) < 1 / 3 := by
  apply blocked_of_near 0
  have h1 : m * t < 1 / 3 := by
    rw [lt_div_iff₀ (by positivity)] at htb; nlinarith
  have h0 : 0 < m * t := mul_pos hm ht
  push_cast; rw [sub_zero, abs_of_pos h0]; exact h1

/-- **Outcome A (no handover).**  If `ρ = M/m ∈ [3j+1, 3j+2]`, the subject is lonely at the slow
reading's class-1 instant `1/(3m)`, and at no earlier positive instant. -/
theorem place_A {m M : ℝ} (hm : 0 < m) (j : ℤ) (h1 : 3 * (j : ℝ) + 1 ≤ M / m)
    (h2 : M / m ≤ 3 * (j : ℝ) + 2) :
    LonelyPair m M (1 / (3 * m)) ∧ ∀ t, 0 < t → t < 1 / (3 * m) → ¬ LonelyPair m M t := by
  refine ⟨⟨?_, ?_⟩, fun t ht htb h => ?_⟩
  · have e : m * (1 / (3 * m)) = ((0 : ℤ) : ℝ) + 1 / 3 := by field_simp; push_cast; ring
    rw [e]; exact clear_of_between 0 le_rfl (by linarith)
  · have e : M * (1 / (3 * m)) = (M / m) / 3 := by field_simp
    rw [e]
    apply clear_of_between j <;> linarith
  · exact absurd h.1 (not_le.mpr (blocked_before_bound hm ht htb))

/-- **Outcome B (one handover).**  If `|ρ − 3k| < 1` with `ρ = M/m`, `m ≤ M`, then `k ≥ 1`; the
subject is lonely at the fast reading's opening `(3k+1)/(3M)` and at no earlier positive instant;
and in the view through the fast reading (unit `M/(3k+1)`) the slow reading's coordinate
`m(3k+1)/M` lies in `(1, 2)`. -/
theorem place_B {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (k : ℤ) (hk : |M / m - 3 * (k : ℝ)| < 1) :
    1 ≤ k ∧
    (1 < m * (3 * k + 1) / M ∧ m * (3 * k + 1) / M < 2) ∧
    LonelyPair m M ((3 * k + 1) / (3 * M)) ∧
    ∀ t, 0 < t → t < (3 * k + 1) / (3 * M) → ¬ LonelyPair m M t := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hρ1 : 1 ≤ M / m := by rw [le_div_iff₀ hm]; linarith
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hk
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast this
    omega
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  -- ρ ∈ (3k − 1, 3k + 1) as products
  have hMlo : (3 * (k : ℝ) - 1) * m < M := by
    have := (lt_div_iff₀ hm).mp (show 3 * (k : ℝ) - 1 < M / m by linarith); linarith
  have hMhi : M < (3 * (k : ℝ) + 1) * m := by
    have := (div_lt_iff₀ hm).mp (show M / m < 3 * (k : ℝ) + 1 by linarith); linarith
  have hc1 : 1 < m * (3 * k + 1) / M := by rw [lt_div_iff₀ hM]; linarith
  have hc2 : m * (3 * k + 1) / M < 2 := by
    rw [div_lt_iff₀ hM]; nlinarith
  refine ⟨hk1, ⟨hc1, hc2⟩, ⟨?_, ?_⟩, fun t ht htb h => ?_⟩
  · have e : m * ((3 * k + 1) / (3 * M)) = (m * (3 * k + 1) / M) / 3 := by
      field_simp
    rw [e]; apply clear_of_between 0 <;> push_cast <;> linarith
  · have e : M * ((3 * k + 1) / (3 * M)) = (k : ℝ) + 1 / 3 := by field_simp
    rw [e]; exact clear_of_between k le_rfl (by linarith)
  · rcases lt_or_ge t (1 / (3 * m)) with h0 | h0
    · exact absurd h.1 (not_le.mpr (blocked_before_bound hm ht h0))
    · -- the fast reading lies in (k − 1/3, k + 1/3)
      have hMt_lo : (k : ℝ) - 1 / 3 < M * t := by
        have e : M * (1 / (3 * m)) = (M / m) / 3 := by field_simp
        have : M * (1 / (3 * m)) ≤ M * t := mul_le_mul_of_nonneg_left h0 hM.le
        rw [e] at this; linarith
      have hMt_hi : M * t < (k : ℝ) + 1 / 3 := by
        have e : M * ((3 * k + 1) / (3 * M)) = (k : ℝ) + 1 / 3 := by field_simp
        have := mul_lt_mul_of_pos_left htb hM
        rw [e] at this; exact this
      have hb : circDist (M * t) < 1 / 3 :=
        blocked_of_near k (by rw [abs_lt]; constructor <;> linarith)
      exact absurd h.2 (not_le.mpr hb)

/-! ## The link to the cascade -/

open MomentIterationN

theorem three_inv : ((3 : ℕ) : ℝ)⁻¹ = 1 / 3 := by norm_num

theorem lonely_of_pair {m M t : ℝ} (h : LonelyPair m M t) : Lonely 3 ({m, M} : Finset ℝ) t := by
  intro d hd
  rw [three_inv]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact h.1
  · exact h.2

theorem pos_pair {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) : ∀ d ∈ ({m, M} : Finset ℝ), 0 < d := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact hm
  · exact lt_of_lt_of_le hm hmM

/-- **Outcome A, the cascade.**  The bound `1/(3m)` is fixed: no move. -/
theorem cascade_place_A {m M : ℝ} (hm : 0 < m) (j : ℤ) (h1 : 3 * (j : ℝ) + 1 ≤ M / m)
    (h2 : M / m ≤ 3 * (j : ℝ) + 2) :
    move 3 ({m, M} : Finset ℝ) (1 / (3 * m)) = 1 / (3 * m) :=
  TerminationThree.move_eq_self_of_lonely (lonely_of_pair (place_A hm j h1 h2).1)

/-- **Outcome B, the cascade.**  The first move from the bound lands exactly at the fast reading's
opening `(3k+1)/(3M)`, and that instant is fixed. -/
theorem cascade_place_B {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (k : ℤ)
    (hk : |M / m - 3 * (k : ℝ)| < 1) :
    move 3 ({m, M} : Finset ℝ) (1 / (3 * m)) = (3 * k + 1) / (3 * M) ∧
    move 3 ({m, M} : Finset ℝ) ((3 * k + 1) / (3 * M)) = (3 * k + 1) / (3 * M) := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  obtain ⟨-, -, hpair, -⟩ := place_B hm hmM k hk
  have hl := lonely_of_pair hpair
  refine ⟨le_antisymm ?_ ?_, TerminationThree.move_eq_self_of_lonely hl⟩
  · -- no move overshoots a lonely instant
    apply move_le_of_lonely (pos_pair hm hmM) hl
    by_contra hc
    push Not at hc
    have hpos : 0 < (3 * (k : ℝ) + 1) / (3 * M) := by
      obtain ⟨hk1, -⟩ := place_B hm hmM k hk
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      positivity
    exact absurd hpair.1 (not_le.mpr (blocked_before_bound hm hpos hc))
  · -- the fast reading is in the way at the bound, and its opening is the place
    have hnear : |M * (1 / (3 * m)) - k| < ((3 : ℕ) : ℝ)⁻¹ := by
      rw [three_inv]
      have e : M * (1 / (3 * m)) - k = (M / m - 3 * k) / 3 := by field_simp
      rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hw : inWay 3 M (1 / (3 * m)) :=
      lt_of_le_of_lt (circDist_le_abs_sub_int _ k) hnear
    have hmem : M ∈ ({m, M} : Finset ℝ) := by simp
    have hopen := nextOpening_eq (n := 3) hM hnear
    have e : ((k : ℝ) + ((3 : ℕ) : ℝ)⁻¹) / M = (3 * k + 1) / (3 * M) := by
      rw [three_inv]; field_simp
    rw [← e, ← hopen]
    exact nextOpening_le_move hmem hw

/-! ## The reduction from an arrangement to its two reading sizes -/

/-- The conjecture's lonely predicate for subject `k` at time `t` (as in `LonelyRunnerAtN 3`). -/
def SubjectLonely (v : Fin 3 → ℝ) (k : Fin 3) (t : ℝ) : Prop :=
  ∀ l : Fin 3, l ≠ k → ((3 : ℕ) : ℝ)⁻¹ ≤ circDist (v l * t - v k * t)

theorem fin3_other (i j k l : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hl : l ≠ k) :
    l = i ∨ l = j := by
  revert i j k l; decide

/-- A reading enters only through its size. -/
theorem circDist_diff_abs (x y t : ℝ) : circDist (x * t - y * t) = circDist (|x - y| * t) := by
  rcases le_or_gt 0 (x - y) with h | h
  · rw [abs_of_nonneg h]; ring_nf
  · rw [abs_of_neg h, ← circDist.symm_neg]; ring_nf

/-- **The reduction.**  For distinct runners `i, j, k`, subject `k` is lonely at `t` exactly when
its two reading sizes, ordered as `m ≤ M`, are both clear at `t`. -/
theorem subject_iff_pair (v : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (t : ℝ) :
    SubjectLonely v k t ↔
      LonelyPair (min |v i - v k| |v j - v k|) (max |v i - v k| |v j - v k|) t := by
  have key : SubjectLonely v k t ↔
      ((1 : ℝ) / 3 ≤ circDist (|v i - v k| * t) ∧ (1 : ℝ) / 3 ≤ circDist (|v j - v k| * t)) := by
    constructor
    · intro h
      have hi := h i hik
      have hj := h j hjk
      rw [three_inv, circDist_diff_abs] at hi hj
      exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩ l hl
      rw [three_inv, circDist_diff_abs]
      rcases fin3_other i j k l hij hik hjk hl with rfl | rfl
      · exact hi
      · exact hj
  rw [key]
  unfold LonelyPair
  rcases le_total |v i - v k| |v j - v k| with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; exact And.comm

/-- For an injective arrangement, the smaller reading size is positive. -/
theorem min_pos_of_injective {v : Fin 3 → ℝ} (hv : Function.Injective v) {i j k : Fin 3}
    (hik : i ≠ k) (hjk : j ≠ k) : 0 < min |v i - v k| |v j - v k| := by
  have h1 : v i - v k ≠ 0 := sub_ne_zero.mpr (fun h => hik (hv h))
  have h2 : v j - v k ≠ 0 := sub_ne_zero.mpr (fun h => hjk (hv h))
  exact lt_min (abs_pos.mpr h1) (abs_pos.mpr h2)

/-- **Arrangement level, outcome A.** -/
theorem arrangement_place_A {v : Fin 3 → ℝ} (hv : Function.Injective v) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (q : ℤ)
    (h1 : 3 * (q : ℝ) + 1 ≤ max |v i - v k| |v j - v k| / min |v i - v k| |v j - v k|)
    (h2 : max |v i - v k| |v j - v k| / min |v i - v k| |v j - v k| ≤ 3 * (q : ℝ) + 2) :
    SubjectLonely v k (1 / (3 * min |v i - v k| |v j - v k|)) ∧
    ∀ t, 0 < t → t < 1 / (3 * min |v i - v k| |v j - v k|) → ¬ SubjectLonely v k t := by
  obtain ⟨hA, hfirst⟩ := place_A (min_pos_of_injective hv hik hjk) q h1 h2
  exact ⟨(subject_iff_pair v hij hik hjk _).mpr hA,
    fun t ht htb h => hfirst t ht htb ((subject_iff_pair v hij hik hjk t).mp h)⟩

/-- **Arrangement level, outcome B.** -/
theorem arrangement_place_B {v : Fin 3 → ℝ} (hv : Function.Injective v) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (q : ℤ)
    (hq : |max |v i - v k| |v j - v k| / min |v i - v k| |v j - v k| - 3 * (q : ℝ)| < 1) :
    SubjectLonely v k ((3 * q + 1) / (3 * max |v i - v k| |v j - v k|)) ∧
    ∀ t, 0 < t → t < (3 * q + 1) / (3 * max |v i - v k| |v j - v k|) →
      ¬ SubjectLonely v k t := by
  obtain ⟨-, -, hB, hfirst⟩ :=
    place_B (min_pos_of_injective hv hik hjk) (min_le_max) q hq
  exact ⟨(subject_iff_pair v hij hik hjk _).mpr hB,
    fun t ht htb h => hfirst t ht htb ((subject_iff_pair v hij hik hjk t).mp h)⟩

end LRC.SpecN.OrderThreePlace
