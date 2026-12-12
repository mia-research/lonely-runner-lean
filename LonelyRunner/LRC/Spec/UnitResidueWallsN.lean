import LonelyRunner.LRC.Spec.OrderFourWordsN

/-!
# Residue walls at any order `n`: the band test, the entry criterion, post-class entries

2026-12-12.  Companion to `docs/n8/lower/ORDER5_DISPLACEMENT_v9.md` §20.  Every statement is for a
general order `n ≥ 2` (threshold `1/n`), so it applies at order eight unchanged.

* `clear_of_mod`, `mod_of_clear` — a reading whose position (reading times instant) is `z/(n b)`
  (integers, `b > 0`) is clear exactly when `b ≤ z mod (n b) ≤ (n − 1) b`.
* `clear_of_int_not_dvd`, `grid_global` — the `φ(n)` global isolation of every grid: integer speeds
  pairwise distinct mod `n` are lonely, for every runner, at `u/n` for every `u` coprime to `n`.
* `word_left_end` — a lonely instant with lap word `m` can be moved left to the word's left end,
  which is lonely and is the lower-edge entry `(m_i + 1/n)/d_i` of some reading `i`.
* `exists_lonely_iff_entry` — integer readings have a lonely instant iff some reading `i` and some
  lap `m ≥ 0` have every remainder `K_j (n m + 1) mod (n K_i)` in `[K_i, (n − 1) K_i]`.
* `post_class_entry` — after a global class `u/n`, the instant `(u e + c)/(n e)` is clear for a
  reading `K` when its class residue `r = u K mod n` satisfies
  `e ≤ r e + c K − w n e ≤ (n − 1) e` for some lap shift `w`.  With `c = 1`, `w = 0` this is the
  zero-cluster first exit; with `c = 2` it is the upper-pinner re-entry (external notes,
  2026-12-12, re-derived).

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.UnitResidueWalls

open LRC.SpecN.OrderFourWords

/-- A clear point lies in the band of its own floor. -/
theorem band_of_clear {n : ℕ} {x : ℝ} (h : (n : ℝ)⁻¹ ≤ circDist x) :
    (⌊x⌋ : ℝ) + (n : ℝ)⁻¹ ≤ x ∧ x ≤ (⌊x⌋ : ℝ) + 1 - (n : ℝ)⁻¹ := by
  unfold circDist at h
  rw [← Int.self_sub_floor] at h
  exact ⟨by linarith [(le_min_iff.mp h).1], by linarith [(le_min_iff.mp h).2]⟩

/-- **Band test, sufficiency.** -/
theorem clear_of_mod {n : ℕ} (hn : 2 ≤ n) {b z : ℤ} (hb : 0 < b)
    (h1 : b ≤ z % ((n : ℤ) * b)) (h2 : z % ((n : ℤ) * b) ≤ ((n : ℤ) - 1) * b) :
    (n : ℝ)⁻¹ ≤ circDist ((z : ℝ) / ((n : ℝ) * b)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < (n : ℝ) * b := mul_pos hn' hb'
  set N : ℤ := (n : ℤ) * b with hN
  set q : ℤ := z / N
  set r : ℤ := z % N
  have hz : z = N * q + r := (Int.mul_ediv_add_emod z N).symm
  have hzR : (z : ℝ) = (n : ℝ) * b * q + r := by
    have := congrArg (fun w : ℤ => (w : ℝ)) hz
    simp only [hN] at this; push_cast at this; linarith
  have hsplit : (z : ℝ) / ((n : ℝ) * b) = (q : ℝ) + (r : ℝ) / ((n : ℝ) * b) := by
    rw [hzR]; field_simp
  have h1' : (b : ℝ) ≤ r := by exact_mod_cast h1
  have h2' : (r : ℝ) ≤ ((n : ℝ) - 1) * b := by
    have := (Int.cast_le (R := ℝ)).mpr h2; push_cast at this; linarith
  have hlow : (n : ℝ)⁻¹ ≤ (r : ℝ) / ((n : ℝ) * b) := by
    rw [le_div_iff₀ hpos]
    have e : (n : ℝ)⁻¹ * ((n : ℝ) * b) = b := by field_simp
    rw [e]; exact h1'
  have hhigh : (r : ℝ) / ((n : ℝ) * b) ≤ 1 - (n : ℝ)⁻¹ := by
    rw [div_le_iff₀ hpos]
    have e : (1 - (n : ℝ)⁻¹) * ((n : ℝ) * b) = ((n : ℝ) - 1) * b := by field_simp
    rw [e]; exact h2'
  apply clear_of_between_n hn q
  · rw [hsplit]; linarith
  · rw [hsplit]; linarith

/-- **Band test, necessity.** -/
theorem mod_of_clear {n : ℕ} (hn : 2 ≤ n) {b z : ℤ} (hb : 0 < b)
    (h : (n : ℝ)⁻¹ ≤ circDist ((z : ℝ) / ((n : ℝ) * b))) :
    b ≤ z % ((n : ℤ) * b) ∧ z % ((n : ℤ) * b) ≤ ((n : ℤ) - 1) * b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hpos : (0 : ℝ) < (n : ℝ) * b := mul_pos hn' hb'
  set N : ℤ := (n : ℤ) * b with hN
  have hN0 : 0 < N := by simp only [hN]; positivity
  set q : ℤ := z / N
  set r : ℤ := z % N
  have hz : z = N * q + r := (Int.mul_ediv_add_emod z N).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg z hN0.ne'
  have hrN : r < N := Int.emod_lt_of_pos z hN0
  have hzR : (z : ℝ) = (n : ℝ) * b * q + r := by
    have := congrArg (fun w : ℤ => (w : ℝ)) hz
    simp only [hN] at this; push_cast at this; linarith
  have hsplit : (z : ℝ) / ((n : ℝ) * b) = (q : ℝ) + (r : ℝ) / ((n : ℝ) * b) := by
    rw [hzR]; field_simp
  have hr0' : (0 : ℝ) ≤ (r : ℝ) / ((n : ℝ) * b) := div_nonneg (by exact_mod_cast hr0) hpos.le
  have hr1' : (r : ℝ) / ((n : ℝ) * b) < 1 := by
    rw [div_lt_one hpos]
    have := (Int.cast_lt (R := ℝ)).mpr hrN; simp only [hN] at this; push_cast at this; exact this
  have hfl : ⌊(z : ℝ) / ((n : ℝ) * b)⌋ = q := by
    rw [Int.floor_eq_iff, hsplit]; constructor <;> linarith
  obtain ⟨hl, hu⟩ := band_of_clear h
  rw [hfl, hsplit] at hl hu
  have hl' : (n : ℝ)⁻¹ ≤ (r : ℝ) / ((n : ℝ) * b) := by linarith
  have hu' : (r : ℝ) / ((n : ℝ) * b) ≤ 1 - (n : ℝ)⁻¹ := by linarith
  rw [le_div_iff₀ hpos] at hl'
  rw [div_le_iff₀ hpos] at hu'
  have e1 : (n : ℝ)⁻¹ * ((n : ℝ) * b) = b := by field_simp
  have e2 : (1 - (n : ℝ)⁻¹) * ((n : ℝ) * b) = ((n : ℝ) - 1) * b := by field_simp
  rw [e1] at hl'
  rw [e2] at hu'
  constructor
  · exact_mod_cast hl'
  · have : ((r : ℤ) : ℝ) ≤ (((n : ℤ) - 1) * b : ℤ) := by push_cast; linarith
    exact_mod_cast this

/-- An integer not divisible by `n`, divided by `n`, is clear. -/
theorem clear_of_int_not_dvd {n : ℕ} (hn : 2 ≤ n) (z : ℤ) (h : ¬ (n : ℤ) ∣ z) :
    (n : ℝ)⁻¹ ≤ circDist ((z : ℝ) / n) := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr0 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z hn0.ne'
  have hrn : z % (n : ℤ) < n := Int.emod_lt_of_pos z hn0
  have hne : z % (n : ℤ) ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  have key := clear_of_mod (b := 1) (z := z) hn one_pos
    (by rw [mul_one]; omega) (by rw [mul_one]; omega)
  simpa using key

/-- **The `φ(n)` global isolation of every grid.**  Integer speeds pairwise distinct mod `n`:
every runner is lonely at `u/n` for every `u` coprime to `n`. -/
theorem grid_global {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ)
    (hv : ∀ i j, i ≠ j → ¬ (n : ℤ) ∣ (v i - v j)) (u : ℤ) (hu : IsCoprime u (n : ℤ))
    (i j : Fin n) (hij : i ≠ j) :
    (n : ℝ)⁻¹ ≤ circDist ((v i : ℝ) * ((u : ℝ) / n) - (v j : ℝ) * ((u : ℝ) / n)) := by
  have e : (v i : ℝ) * ((u : ℝ) / n) - (v j : ℝ) * ((u : ℝ) / n)
      = (((v i - v j) * u : ℤ) : ℝ) / n := by push_cast; ring
  rw [e]
  apply clear_of_int_not_dvd hn
  intro hd
  exact hv i j hij (hu.symm.dvd_of_dvd_mul_right hd)

/-- **Word left end.**  A lonely instant `θ` with lap word `m` moves left to the left end of its
word interval, which is lonely and is the lower-edge entry of some reading `i`. -/
theorem word_left_end {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ)
    (hd : ∀ j, 0 < d j) (m : ι → ℤ) (θ : ℝ)
    (hθ : ∀ j, (m j : ℝ) + (n : ℝ)⁻¹ ≤ d j * θ ∧ d j * θ ≤ (m j : ℝ) + 1 - (n : ℝ)⁻¹) :
    ∃ i, ((m i : ℝ) + (n : ℝ)⁻¹) / d i ≤ θ ∧ ∀ j,
      (m j : ℝ) + (n : ℝ)⁻¹ ≤ d j * (((m i : ℝ) + (n : ℝ)⁻¹) / d i) ∧
      d j * (((m i : ℝ) + (n : ℝ)⁻¹) / d i) ≤ (m j : ℝ) + 1 - (n : ℝ)⁻¹ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => ((m j : ℝ) + (n : ℝ)⁻¹) / d j) Finset.univ_nonempty
  have hL : ((m i : ℝ) + (n : ℝ)⁻¹) / d i ≤ θ := by
    rw [div_le_iff₀ (hd i)]; linarith [(hθ i).1, mul_comm (d i) θ]
  refine ⟨i, hL, fun j => ⟨?_, ?_⟩⟩
  · have := hi j (Finset.mem_univ j)
    rw [div_le_iff₀ (hd j)] at this
    linarith [mul_comm (d j) (((m i : ℝ) + (n : ℝ)⁻¹) / d i)]
  · calc d j * (((m i : ℝ) + (n : ℝ)⁻¹) / d i) ≤ d j * θ :=
          mul_le_mul_of_nonneg_left hL (hd j).le
      _ ≤ (m j : ℝ) + 1 - (n : ℝ)⁻¹ := (hθ j).2

/-- **Entry criterion.**  Positive integer readings have a lonely instant iff some reading `i`
and lap `m ≥ 0` put every remainder `K_j (n m + 1) mod (n K_i)` in `[K_i, (n − 1) K_i]`. -/
theorem exists_lonely_iff_entry {n : ℕ} (hn : 2 ≤ n) {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ι → ℤ) (hK : ∀ j, 0 < K j) :
    (∃ θ : ℝ, 0 < θ ∧ ∀ j, (n : ℝ)⁻¹ ≤ circDist ((K j : ℝ) * θ)) ↔
      ∃ i, ∃ m : ℤ, 0 ≤ m ∧ ∀ j,
        K i ≤ (K j * ((n : ℤ) * m + 1)) % ((n : ℤ) * K i) ∧
        (K j * ((n : ℤ) * m + 1)) % ((n : ℤ) * K i) ≤ ((n : ℤ) - 1) * K i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  constructor
  · rintro ⟨θ, hθ0, hθ⟩
    have hd : ∀ j, (0 : ℝ) < K j := fun j => by exact_mod_cast hK j
    obtain ⟨i, -, hw⟩ := word_left_end (n := n) (fun j => (K j : ℝ)) hd
      (fun j => ⌊(K j : ℝ) * θ⌋) θ (fun j => band_of_clear (hθ j))
    refine ⟨i, ⌊(K i : ℝ) * θ⌋, Int.floor_nonneg.mpr (mul_pos (hd i) hθ0).le, fun j => ?_⟩
    have hKi : (0 : ℝ) < K i := hd i
    have e : (K j : ℝ) * ((((⌊(K i : ℝ) * θ⌋ : ℤ) : ℝ) + (n : ℝ)⁻¹) / (K i : ℝ))
        = ((K j * ((n : ℤ) * ⌊(K i : ℝ) * θ⌋ + 1) : ℤ) : ℝ) / ((n : ℝ) * (K i : ℝ)) := by
      push_cast; field_simp
    have hc := clear_of_between_n hn _ (hw j).1 (hw j).2
    rw [e] at hc
    exact mod_of_clear hn (hK i) hc
  · rintro ⟨i, m, hm, hj⟩
    have hKi : (0 : ℝ) < K i := by exact_mod_cast hK i
    refine ⟨(((n : ℤ) * m + 1 : ℤ) : ℝ) / ((n : ℝ) * K i), ?_, fun j => ?_⟩
    · apply div_pos _ (mul_pos hn' hKi)
      have : (0 : ℤ) < (n : ℤ) * m + 1 := by positivity
      exact_mod_cast this
    · have e : (K j : ℝ) * ((((n : ℤ) * m + 1 : ℤ) : ℝ) / ((n : ℝ) * K i))
          = ((K j * ((n : ℤ) * m + 1) : ℤ) : ℝ) / ((n : ℝ) * K i) := by push_cast; ring
      rw [e]
      exact clear_of_mod hn (hK i) (hj j).1 (hj j).2

/-- **Post-class entry.**  After the class `u/n`, the instant `(u e + c)/(n e)` is clear for a
reading `K` whose class residue `r = u K mod n` satisfies `e ≤ r e + c K − w n e ≤ (n − 1) e`
for some lap shift `w`.  (`c = 1, w = 0`: the zero-cluster first exit; `c = 2`: the
upper-pinner re-entry.) -/
theorem post_class_entry {n : ℕ} (hn : 2 ≤ n) {u e c K w : ℤ} (he : 0 < e)
    (h1 : e ≤ ((u * K) % n) * e + c * K - w * n * e)
    (h2 : ((u * K) % n) * e + c * K - w * n * e ≤ ((n : ℤ) - 1) * e) :
    (n : ℝ)⁻¹ ≤ circDist ((K : ℝ) * (((u * e + c : ℤ) : ℝ) / ((n : ℝ) * e))) := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  set r : ℤ := (u * K) % n
  set q : ℤ := (u * K) / n
  have hqr : u * K = n * q + r := (Int.mul_ediv_add_emod (u * K) n).symm
  set a : ℤ := r * e + c * K - w * n * e
  have hz : K * (u * e + c) = a + (n * e) * (q + w) := by
    simp only [a]; linear_combination e * hqr
  have ha0 : 0 ≤ a := by linarith
  have hane : a < n * e := by nlinarith
  have hmod : (K * (u * e + c)) % ((n : ℤ) * e) = a := by
    rw [hz, Int.add_mul_emod_self_left, Int.emod_eq_of_lt ha0 hane]
  have eR : (K : ℝ) * (((u * e + c : ℤ) : ℝ) / ((n : ℝ) * e))
      = ((K * (u * e + c) : ℤ) : ℝ) / ((n : ℝ) * e) := by push_cast; ring
  rw [eR]
  exact clear_of_mod hn he (by rw [hmod]; exact h1) (by rw [hmod]; exact h2)

end LRC.SpecN.UnitResidueWalls
