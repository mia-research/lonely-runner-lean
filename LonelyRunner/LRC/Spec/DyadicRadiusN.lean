import LonelyRunner.LRC.Spec.DyadicCapN
import LonelyRunner.LRC.Spec.DeformationN

/-!
# An explicit radius for the dyadic families (`four_high`, `layered`)

2026-12-12.  Companion to `DyadicCapN`.  `DyadicNbhdN.four_high_nbhd` / `layered_nbhd` give an
unnamed neighbourhood; here the neighbourhood is a closed box of explicit radius.

**The derivation.**  At scale `2^e` (`P = 2^e`, `M = 8P = 2^(e+3)`):

1. Clearance at `u` depends only on `u mod M` (`clr_emod`), and an odd `u` stays odd mod `M`
   (`odd_emod`); so the clear odd numerator can be taken in `(0, M)` (`reduce_numerator`).
2. A clear odd numerator, at a reading of valuation not exactly `e`, has its residue
   `r = u K mod M` strictly inside: `P < r < 7P` (`residue_strict`; the same edge avoidance as
   `DyadicNbhd.strict_of_clr`).  `r` is an integer, so `P + 1 ≤ r ≤ 7P − 1`, and
   `circDist (K · u / M) ≥ 1/8 + 1/M` (`margin_of_strict`).
3. `v = c · w`, instant `θ' = u / (M c)`: the separation of runner `i` is `(w i − w k) · u / M`, so
   the margin is `1/M` (`margin_at_instant`).  If every speed moves by at most `η`, each reading moves
   by at most `2η` and its phase at `θ'` by at most `2η θ'` (`Deformation.lonelyAt_of_close`, which
   uses that `circDist` is 1-Lipschitz, `circDist_lipschitz`).  `2η θ' ≤ 1/M` iff `η ≤ c / (2u)`
   (`lonelyAt_of_radius_clr`).  With `u < M`, `c / 2^(e+4) ≤ c / (2u)`.

* `four_high_radius`, `layered_radius` — subject `k` of `v = c · w` (`c > 0`, `w` integer and
  injective), the family's valuation hypotheses and no reading of valuation exactly `e`: an odd
  `u ∈ (0, 2^(e+3))` with every reading clear at `u`, such that every real `v'` with
  `|v' i − v i| ≤ c / (2u)` for all `i` (in particular every `v'` with `|v' i − v i| ≤ c / 2^(e+4)`)
  has subject `k` lonely at `θ' = u / (2^(e+3) · c)`; every injective such `v'` has
  `LandsBy v' k θ'` (cascade fixed point at or before `θ'`); and `θ' < 1 / c`.

**Scope.**  Commensurable `v = c · w` with `c > 0` and `w : Fin 8 → ℤ` injective; one subject `k`;
the valuation hypotheses of `four_high` / `layered` on the readings `w i − w k`, plus `hmid` (no
reading of valuation exactly `e`).  The perturbed `v'` is any real `Fin 8 → ℝ` in the closed box
(rational or irrational, not assumed positive; injectivity only for the `LandsBy` clause).  Nothing
is said about arrangements outside the box.  The landing is **bounded above, not located**.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.DyadicRadius

open LRC.Spec Arrangement LRC.SpecN.DyadicScale LRC.SpecN.DyadicSubject LRC.SpecN.DyadicCap
open LRC.SpecN.UnitResidueNbhd

/-- **Clearance depends only on the numerator mod `2^(k+3)`.** -/
theorem clr_emod (k : ℕ) (K u : ℤ) : Clr k K (u % 2 ^ (k + 3)) ↔ Clr k K u := by
  have e : (u % 2 ^ (k + 3)) * K % 2 ^ (k + 3) = u * K % 2 ^ (k + 3) := by
    rw [Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.mul_emod]
  simp only [Clr, e]

theorem odd_emod (k : ℕ) {u : ℤ} (hu : Odd u) : Odd (u % 2 ^ (k + 3)) := by
  have e : u % 2 ^ (k + 3) = u - 2 * (2 ^ (k + 2) * (u / 2 ^ (k + 3))) := by
    rw [Int.emod_def]; ring
  rw [e]
  exact hu.sub_even ⟨2 ^ (k + 2) * (u / 2 ^ (k + 3)), by ring⟩

/-- **The clear odd numerator can be taken in `(0, 2^(k+3))`.** -/
theorem reduce_numerator {ι : Type*} (K : ι → ℤ) (k : ℕ) {u : ℤ} (hu : Odd u)
    (hcl : ∀ j, Clr k (K j) u) :
    ∃ u' : ℤ, Odd u' ∧ 0 < u' ∧ u' < 2 ^ (k + 3) ∧ ∀ j, Clr k (K j) u' := by
  have hM : (0 : ℤ) < 2 ^ (k + 3) := by positivity
  have hodd := odd_emod k hu
  have h0 : 0 ≤ u % 2 ^ (k + 3) := Int.emod_nonneg _ hM.ne'
  have hne : u % 2 ^ (k + 3) ≠ 0 := by
    intro h; rw [h] at hodd; exact (Int.not_even_iff_odd.mpr hodd) ⟨0, rfl⟩
  refine ⟨u % 2 ^ (k + 3), hodd, lt_of_le_of_ne h0 (Ne.symm hne), Int.emod_lt_of_pos _ hM,
    fun j => (clr_emod k (K j) u).mpr (hcl j)⟩

/-- **Strictly inside.**  A clear odd numerator at a reading of valuation not exactly `k`: the
residue avoids both edges, `2^k < u K mod 2^(k+3) < 7 · 2^k`. -/
theorem residue_strict (k : ℕ) {K u : ℤ} (hu : Odd u) (h : Clr k K u)
    (hmid : ¬ ((2 : ℤ) ^ k ∣ K ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ K)) :
    (2 : ℤ) ^ k < (u * K) % 2 ^ (k + 3) ∧ (u * K) % 2 ^ (k + 3) < 7 * 2 ^ k := by
  set P : ℤ := 2 ^ k with hPdef
  have hP : 0 < P := by positivity
  have e3 : (2 : ℤ) ^ (k + 3) = 8 * P := by rw [hPdef, pow_add]; ring
  have e1 : (2 : ℤ) ^ (k + 1) = 2 * P := by rw [hPdef, pow_add]; ring
  obtain ⟨h1, h2⟩ := h
  rw [e3] at h1 h2 ⊢
  set r := (u * K) % (8 * P) with hr
  set q := (u * K) / (8 * P) with hq
  have hdiv : u * K = 8 * P * q + r := by rw [hr, hq]; exact (Int.mul_ediv_add_emod _ _).symm
  have hne : r ≠ P ∧ r ≠ 7 * P := by
    by_cases hA : (2 : ℤ) ^ k ∣ K
    · have hB : 2 * P ∣ K := by
        rw [← e1]; by_contra hB; exact hmid ⟨hA, hB⟩
      have hr2 : 2 * P ∣ r := by
        have hx : 2 * P ∣ u * K := Dvd.dvd.mul_left hB u
        have hy : 2 * P ∣ 8 * P * q := ⟨4 * q, by ring⟩
        have : r = u * K - 8 * P * q := by linarith
        rw [this]; exact dvd_sub hx hy
      obtain ⟨m, hm⟩ := hr2
      constructor
      · intro he
        have : P * (2 * m - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact hP.ne' h0
        · omega
      · intro he
        have : P * (2 * m - 7) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact hP.ne' h0
        · omega
    · have hnot : ¬ P ∣ u * K := by
        intro hd
        apply hA
        have hc : IsCoprime P u := coprime_two_pow_of_odd k hu
        exact hc.dvd_of_dvd_mul_left hd
      have hrP : P ∣ r → False := by
        intro hd
        apply hnot
        have : u * K = r + P * (8 * q) := by linarith
        rw [this]; exact dvd_add hd ⟨8 * q, rfl⟩
      exact ⟨fun he => hrP ⟨1, by rw [he]; ring⟩, fun he => hrP ⟨7, by rw [he]; ring⟩⟩
  exact ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2⟩

/-- **The margin.**  Same hypotheses: the reading is at least `1/8 + 1/2^(k+3)` from the
integers at `u / 2^(k+3)`. -/
theorem margin_of_strict (k : ℕ) {K u : ℤ} (hu : Odd u) (h : Clr k K u)
    (hmid : ¬ ((2 : ℤ) ^ k ∣ K ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ K)) :
    (8 : ℝ)⁻¹ + 1 / 2 ^ (k + 3) ≤ circDist ((K : ℝ) * ((u : ℝ) / 2 ^ (k + 3))) := by
  obtain ⟨hlo, hhi⟩ := residue_strict k hu h hmid
  set M : ℤ := 2 ^ (k + 3) with hMdef
  set P : ℤ := 2 ^ k with hPdef
  have hP : 0 < P := by positivity
  have eM : M = 8 * P := by rw [hMdef, hPdef, pow_add]; ring
  set r := (u * K) % M with hr
  set q := (u * K) / M with hq
  have hdiv : u * K = M * q + r := by rw [hr, hq]; exact (Int.mul_ediv_add_emod _ _).symm
  have hlo1 : P + 1 ≤ r := by omega
  have hhi1 : r ≤ 7 * P - 1 := by omega
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hMr : ((M : ℤ) : ℝ) = 8 * (P : ℝ) := by rw [eM]; push_cast; ring
  have hM2 : ((2 : ℝ) ^ (k + 3)) = ((M : ℤ) : ℝ) := by rw [hMdef]; push_cast; ring
  have hx : (K : ℝ) * ((u : ℝ) / 2 ^ (k + 3)) = (r : ℝ) / (8 * P) + (q : ℤ) := by
    have hcast : ((u * K : ℤ) : ℝ) = (M : ℝ) * q + r := by exact_mod_cast hdiv
    rw [hM2, hMr]; rw [hMr] at hcast; field_simp
    push_cast at hcast; linarith
  have hlo' : (P : ℝ) + 1 ≤ r := by exact_mod_cast hlo1
  have hhi' : (r : ℝ) ≤ 7 * P - 1 := by
    have := (Int.cast_le (R := ℝ)).mpr hhi1; push_cast at this; linarith
  have hx0 : 0 ≤ (r : ℝ) / (8 * P) := by
    apply div_nonneg _ (by positivity); linarith
  have hx1 : (r : ℝ) / (8 * P) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hfr : Int.fract ((r : ℝ) / (8 * P)) = (r : ℝ) / (8 * P) := Int.fract_eq_self.mpr ⟨hx0, hx1⟩
  rw [hx, circDist_add_intCast, hM2, hMr]
  unfold circDist
  rw [hfr]
  have hb : (8 : ℝ)⁻¹ + 1 / (8 * P) = ((P : ℝ) + 1) / (8 * P) := by field_simp
  rw [hb]
  apply le_min
  · exact div_le_div_of_nonneg_right hlo' (by positivity)
  · rw [show (1 : ℝ) - (r : ℝ) / (8 * P) = (8 * P - r) / (8 * P) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **The margin at the instant `u / (2^(e+3) · c)`** for subject `k` of `v = c · w`. -/
theorem margin_at_instant (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ) (u : ℤ) (hu : Odd u)
    (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∀ i : Fin 8, i ≠ k →
      (8 : ℝ)⁻¹ + 1 / 2 ^ (e + 3) ≤ circDist (sep v k i ((u : ℝ) / (2 ^ (e + 3) * c))) := by
  intro i hi
  rw [sep_eq, hvw i, hvw k]
  have h := margin_of_strict e hu (hcl i hi) (hmid i hi)
  have ex : (c * (w i : ℝ) - c * (w k : ℝ)) * ((u : ℝ) / (2 ^ (e + 3) * c))
      = (((w i - w k : ℤ) : ℤ) : ℝ) * ((u : ℝ) / 2 ^ (e + 3)) := by
    push_cast; field_simp
  rw [ex]; exact h

/-- **The explicit radius at a strictly clear odd numerator.**  Every real `v'` whose speeds are all
within `c / (2u)` of `v` has subject `k` lonely at `u / (2^(e+3) · c)`. -/
theorem lonelyAt_of_radius_clr (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ) (u : ℤ) (hu : Odd u) (hu0 : 0 < u)
    (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k)))
    (v' : Fin 8 → ℝ) (hclose : ∀ i, |v' i - v i| ≤ c / (2 * u)) :
    LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c)) := by
  have hur : (0 : ℝ) < u := by exact_mod_cast hu0
  refine LRC.Deformation.lonelyAt_of_close (margin_at_instant v c hc w hvw k e u hu hcl hmid)
    hclose ?_
  rw [abs_of_pos (by positivity)]
  apply le_of_eq
  field_simp

/-- From `u < 2^(e+3)`: the uniform radius `c / 2^(e+4)` is inside `c / (2u)`, and the instant is
before `1 / c`. -/
theorem radius_le (c : ℝ) (hc : 0 < c) (e : ℕ) (u : ℤ) (hu0 : 0 < u) (hlt : u < 2 ^ (e + 3)) :
    c / 2 ^ (e + 4) ≤ c / (2 * u) ∧ (u : ℝ) / (2 ^ (e + 3) * c) < 1 / c := by
  have hur : (0 : ℝ) < u := by exact_mod_cast hu0
  have hlt' : (u : ℝ) < 2 ^ (e + 3) := by exact_mod_cast hlt
  constructor
  · apply div_le_div_of_nonneg_left hc.le (by positivity)
    rw [pow_succ]; linarith
  · rw [div_lt_div_iff₀ (by positivity) hc]
    nlinarith

/-- **The radius statement for a strictly clear odd numerator in `(0, 2^(e+3))`.** -/
theorem radius_of_clr (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ) (u : ℤ) (hu : Odd u) (hu0 : 0 < u)
    (hlt : u < 2 ^ (e + 3)) (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / (2 * u)) →
      LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
    (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
      LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
    (∀ v' : Fin 8 → ℝ, Function.Injective v' → (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
      LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
    (u : ℝ) / (2 ^ (e + 3) * c) < 1 / c := by
  obtain ⟨hrad, hinst⟩ := radius_le c hc e u hu0 hlt
  have h1 := lonelyAt_of_radius_clr v c hc w hvw k e u hu hu0 hcl hmid
  have h2 : ∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
      LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c)) :=
    fun v' hv' => h1 v' (fun i => le_trans (hv' i) hrad)
  have hθ : (0 : ℝ) < (u : ℝ) / (2 ^ (e + 3) * c) := by
    have : (0 : ℝ) < u := by exact_mod_cast hu0
    positivity
  exact ⟨h1, h2, fun v' hinj hv' => landsBy_of_lonelyAt hinj k hθ (h2 v' hv'), hinst⟩

/-- Reduce a clear odd numerator for the subject's readings to `(0, 2^(e+3))`. -/
theorem reduce_subject (w : Fin 8 → ℤ) (k : Fin 8) (e : ℕ) {u : ℤ} (hu : Odd u)
    (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u) :
    ∃ u' : ℤ, Odd u' ∧ 0 < u' ∧ u' < 2 ^ (e + 3) ∧ ∀ i, i ≠ k → Clr e (w i - w k) u' := by
  obtain ⟨u', h1, h2, h3, h4⟩ :=
    reduce_numerator (fun i : {i : Fin 8 // i ≠ k} => w i.1 - w k) e hu (fun i => hcl i.1 i.2)
  exact ⟨u', h1, h2, h3, fun i hi => h4 ⟨i, hi⟩⟩

/-- **`four_high`: an explicit radius.** -/
theorem four_high_radius (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ u < 2 ^ (e + 3) ∧ (∀ i, i ≠ k → Clr e (w i - w k) u) ∧
      (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / (2 * u)) →
        LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
        LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (∀ v' : Fin 8 → ℝ, Function.Injective v' → (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
        LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (u : ℝ) / (2 ^ (e + 3) * c) < 1 / c := by
  obtain ⟨u0, hu0o, -, hcl0⟩ := four_high_clr_subject w hw k e htop hlow
  obtain ⟨u, hu, hu0, hlt, hcl⟩ := reduce_subject w k e hu0o hcl0
  exact ⟨u, hu, hu0, hlt, hcl, radius_of_clr v c hc w hvw k e u hu hu0 hlt hcl hmid⟩

/-- **`layered`: an explicit radius.** -/
theorem layered_radius (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e m : ℕ) (cut : ℕ → ℕ)
    (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ u < 2 ^ (e + 3) ∧ (∀ i, i ≠ k → Clr e (w i - w k) u) ∧
      (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / (2 * u)) →
        LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
        LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (∀ v' : Fin 8 → ℝ, Function.Injective v' → (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
        LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (u : ℝ) / (2 ^ (e + 3) * c) < 1 / c := by
  obtain ⟨u0, hu0o, -, hcl0⟩ :=
    layered_clr_subject w hw k e m cut hc0 hcm hdec htop hgap hsize
  obtain ⟨u, hu, hu0, hlt, hcl⟩ := reduce_subject w k e hu0o hcl0
  exact ⟨u, hu, hu0, hlt, hcl, radius_of_clr v c hc w hvw k e u hu hu0 hlt hcl hmid⟩

end LRC.SpecN.DyadicRadius

#print axioms LRC.SpecN.DyadicRadius.clr_emod
#print axioms LRC.SpecN.DyadicRadius.odd_emod
#print axioms LRC.SpecN.DyadicRadius.reduce_numerator
#print axioms LRC.SpecN.DyadicRadius.residue_strict
#print axioms LRC.SpecN.DyadicRadius.margin_of_strict
#print axioms LRC.SpecN.DyadicRadius.margin_at_instant
#print axioms LRC.SpecN.DyadicRadius.lonelyAt_of_radius_clr
#print axioms LRC.SpecN.DyadicRadius.radius_le
#print axioms LRC.SpecN.DyadicRadius.radius_of_clr
#print axioms LRC.SpecN.DyadicRadius.reduce_subject
#print axioms LRC.SpecN.DyadicRadius.four_high_radius
#print axioms LRC.SpecN.DyadicRadius.layered_radius
