import LonelyRunner.LRC.Spec.DyadicSubjectN
import LonelyRunner.LRC.Spec.UnitResidueNbhdN

/-!
# Real neighbourhoods of the dyadic families

2026-12-12.  Companion to `docs/n8/MECHANISM_MAP_v6_ADDENDUM_E1038_E1057_v1.md` §4 item 1.

At scale `2^k` a reading of valuation in `[k+1, k+2]` sits at `2·2^k`, `4·2^k` or `6·2^k`, and a
reading of valuation `< k` has a residue not divisible by `2^k`; neither can sit on the edges
`2^k`, `7·2^k`.  So a clear odd numerator is **strictly** clear when no reading has valuation
exactly `k`, and `lonely_nbhd_of_strict` carries it to every real family nearby.

* `strict_of_clr` — clear at `u / 2^(k+3)`, `u` odd, valuation of `K` not exactly `k`: distance
  strictly above `1/8`.
* `four_high_strict`, `layered_strict` — the two families, no reading at valuation exactly `k`:
  one instant at which every reading is strictly clear.
* `four_high_nbhd`, `layered_nbhd` — subject `k` of `v = c · w` (`c > 0`, `w` integer, injective),
  the family's hypotheses on `w i − w k` and none of valuation exactly `e`: every **real** arrangement
  in a neighbourhood of `v` has subject `k` lonely (no injectivity or positivity needed nearby).
* `four_high_nbhd_arrives`, `layered_nbhd_arrives` — the same neighbourhood: for every injective
  arrangement in it, the cascade from the bound arrives (`DoorArrives`).

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.DyadicNbhd

open Filter Topology LRC.Spec Arrangement LRC.SpecN.DyadicScale LRC.SpecN.DyadicSubject
open LRC.SpecN.UnitResidueNbhd LRC.SpecN.UnitResidueWalls

/-- **Strictly clear.**  A clear odd numerator, and a reading whose valuation is not exactly `k`:
the reading is strictly more than `1/8` from the integers. -/
theorem strict_of_clr (k : ℕ) {K u : ℤ} (hu : Odd u) (h : Clr k K u)
    (hmid : ¬ ((2 : ℤ) ^ k ∣ K ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ K)) :
    (8 : ℝ)⁻¹ < circDist ((K : ℝ) * ((u : ℝ) / 2 ^ (k + 3))) := by
  set P : ℤ := 2 ^ k with hPdef
  have hP : 0 < P := by positivity
  have e3 : (2 : ℤ) ^ (k + 3) = 8 * P := by rw [hPdef, pow_add]; ring
  have e1 : (2 : ℤ) ^ (k + 1) = 2 * P := by rw [hPdef, pow_add]; ring
  obtain ⟨h1, h2⟩ := h
  rw [e3] at h1 h2
  set r := (u * K) % (8 * P) with hr
  set q := (u * K) / (8 * P) with hq
  have hdiv : u * K = 8 * P * q + r := by rw [hr, hq]; exact (Int.mul_ediv_add_emod _ _).symm
  -- the residue avoids the two edges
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
  have hlo : P < r := lt_of_le_of_ne h1 (Ne.symm hne.1)
  have hhi : r < 7 * P := lt_of_le_of_ne h2 hne.2
  -- the real instant
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hx : (K : ℝ) * ((u : ℝ) / 2 ^ (k + 3)) = (q : ℝ) + (r : ℝ) / (8 * P) := by
    have hcast : ((u * K : ℤ) : ℝ) = 8 * P * q + r := by exact_mod_cast hdiv
    have h2r : ((2 : ℝ) ^ (k + 3)) = 8 * (P : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) e3; push_cast at this; exact this
    rw [h2r]; field_simp
    push_cast at hcast; linarith
  have hlo' : (P : ℝ) < r := by exact_mod_cast hlo
  have hhi' : (r : ℝ) < 7 * P := by exact_mod_cast hhi
  have key := strict_clear_of_between (n := 8) (by norm_num) (x := (q : ℝ) + (r : ℝ) / (8 * P)) q
    (by
      have : (8 : ℝ)⁻¹ < (r : ℝ) / (8 * P) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      push_cast; linarith)
    (by
      have : (r : ℝ) / (8 * P) < 1 - (8 : ℝ)⁻¹ := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      push_cast; linarith)
  rw [hx]; push_cast at key; exact key

/-- **`four_high`, strictly.** -/
theorem four_high_strict {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ℤ) (hK : ∀ j, K j ≠ 0)
    (k : ℕ) (htop : ∀ j, ¬ (2 : ℤ) ^ (k + 3) ∣ K j)
    (hlow : (Finset.univ.filter (fun j => ¬ (2 : ℤ) ^ k ∣ K j)).card ≤ 3)
    (hmid : ∀ j, ¬ ((2 : ℤ) ^ k ∣ K j ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ K j)) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ j, (8 : ℝ)⁻¹ < circDist ((K j : ℝ) * θ) := by
  obtain ⟨u, hu, hu0, hcl⟩ := four_high_clr K hK k htop hlow
  exact ⟨(u : ℝ) / 2 ^ (k + 3), by positivity, fun j => strict_of_clr k hu (hcl j) (hmid j)⟩

/-- **`layered`, strictly.** -/
theorem layered_strict {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ℤ) (hK : ∀ j, K j ≠ 0)
    (k m : ℕ) (c : ℕ → ℕ) (hc0 : c 0 = k) (hcm : c m = 0) (hdec : ∀ i < m, c (i + 1) < c i)
    (htop : ∀ j, ¬ (2 : ℤ) ^ (k + 3) ∣ K j)
    (hgap : ∀ i, 0 < i → i < m → ∀ j, (2 : ℤ) ^ (c i - 1) ∣ K j → (2 : ℤ) ^ c i ∣ K j)
    (hsize : ∀ i < m, (Finset.univ.filter
      (fun j => (2 : ℤ) ^ c (i + 1) ∣ K j ∧ ¬ (2 : ℤ) ^ c i ∣ K j)).card ≤ 3)
    (hmid : ∀ j, ¬ ((2 : ℤ) ^ k ∣ K j ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ K j)) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ j, (8 : ℝ)⁻¹ < circDist ((K j : ℝ) * θ) := by
  obtain ⟨u, hu, hu0, hcl⟩ := layered_clr K hK k m c hc0 hcm hdec htop hgap hsize
  exact ⟨(u : ℝ) / 2 ^ (k + 3), by positivity, fun j => strict_of_clr k hu (hcl j) (hmid j)⟩

/-- **From strict readings to a neighbourhood of the arrangement.**  `v = c · w`, `c > 0`; if the
readings `w i − w k` (`i ≠ k`) are strictly clear at one `θ > 0`, then every real arrangement near
`v` has subject `k` lonely. -/
theorem nbhd_of_strict_readings (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8)
    (h : ∃ θ : ℝ, 0 < θ ∧ ∀ i : {i : Fin 8 // i ≠ k},
      (8 : ℝ)⁻¹ < circDist (((w i.1 - w k : ℤ) : ℝ) * θ)) :
    ∀ᶠ v' in 𝓝 v, LonelyForSubject v' k := by
  obtain ⟨θ, hθ, hs⟩ := h
  let F : (Fin 8 → ℝ) → ({i : Fin 8 // i ≠ k} → ℝ) := fun v' i => v' i.1 - v' k
  have hF : Continuous F :=
    continuous_pi (fun i => (continuous_apply i.1).sub (continuous_apply k))
  have hstrict : ∀ i, ((8 : ℕ) : ℝ)⁻¹ < circDist (F v i * (θ / c)) := by
    intro i
    have e : F v i * (θ / c) = ((w i.1 - w k : ℤ) : ℝ) * θ := by
      simp only [F, hvw]; push_cast; field_simp
    rw [e]
    have := hs i
    push_cast at this ⊢
    exact this
  have hev := lonely_nbhd_of_strict (n := 8) (F v) (θ / c) hstrict
  have hev' := hF.continuousAt.tendsto.eventually hev
  filter_upwards [hev'] with v' hv'
  refine ⟨θ / c, div_pos hθ hc, fun i hi => ?_⟩
  rw [sep_eq]
  have := hv' ⟨i, hi⟩
  push_cast at this
  exact this

/-- **`four_high`: a real neighbourhood.**  Subject `k` of `v = c · w`; the `four_high` hypotheses on
the readings `w i − w k`, and no reading of valuation exactly `e`. -/
theorem four_high_nbhd (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∀ᶠ v' in 𝓝 v, LonelyForSubject v' k := by
  classical
  apply nbhd_of_strict_readings v c hc w hvw k
  let K : {i : Fin 8 // i ≠ k} → ℤ := fun i => w i.1 - w k
  have hlow' : (Finset.univ.filter (fun i : {i : Fin 8 // i ≠ k} => ¬ (2 : ℤ) ^ e ∣ K i)).card ≤ 3 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun i => i.1) ?_ ?_) hlow
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
      exact ⟨i.2, hi⟩
    · intro i _ j _ h; exact Subtype.ext h
  exact four_high_strict K (fun i => readings_ne_zero hw i.2) e (fun i => htop i.1 i.2) hlow'
    (fun i => hmid i.1 i.2)

/-- **`layered`: a real neighbourhood.** -/
theorem layered_nbhd (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e m : ℕ) (cut : ℕ → ℕ)
    (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∀ᶠ v' in 𝓝 v, LonelyForSubject v' k := by
  classical
  apply nbhd_of_strict_readings v c hc w hvw k
  let K : {i : Fin 8 // i ≠ k} → ℤ := fun i => w i.1 - w k
  have hsize' : ∀ i < m, (Finset.univ.filter (fun j : {i : Fin 8 // i ≠ k} =>
      (2 : ℤ) ^ cut (i + 1) ∣ K j ∧ ¬ (2 : ℤ) ^ cut i ∣ K j)).card ≤ 3 := by
    intro i hi
    refine le_trans (Finset.card_le_card_of_injOn (fun j => j.1) ?_ ?_) (hsize i hi)
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hj ⊢
      exact ⟨j.2, hj⟩
    · intro a _ b _ h; exact Subtype.ext h
  exact layered_strict K (fun i => readings_ne_zero hw i.2) e m cut hc0 hcm hdec
    (fun i => htop i.1 i.2) (fun i h0 h1 j => hgap i h0 h1 j.1 j.2) hsize' (fun i => hmid i.1 i.2)

/-- **The cascade arrives** for every injective arrangement in the `four_high` neighbourhood. -/
theorem four_high_nbhd_arrives (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∀ᶠ v' in 𝓝 v, Function.Injective v' → DoorArrives v' k := by
  filter_upwards [four_high_nbhd v c hc w hw hvw k e htop hlow hmid] with v' hv' hinj
  exact (doorArrives_iff hinj k).mpr hv'

/-- **The cascade arrives** for every injective arrangement in the `layered` neighbourhood. -/
theorem layered_nbhd_arrives (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e m : ℕ) (cut : ℕ → ℕ)
    (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∀ᶠ v' in 𝓝 v, Function.Injective v' → DoorArrives v' k := by
  filter_upwards [layered_nbhd v c hc w hw hvw k e m cut hc0 hcm hdec htop hgap hsize hmid]
    with v' hv' hinj
  exact (doorArrives_iff hinj k).mpr hv'

end LRC.SpecN.DyadicNbhd
