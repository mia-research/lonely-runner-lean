import LonelyRunner.LRC.Spec.UnitResidueWallsN

/-!
# Neighbourhoods at any order `n`: interior instants, word cones, singleton survival, the mirror,
# and the unit-residue theorem

2026-12-12.  Companion to `docs/n8/lower/ORDER5_DISPLACEMENT_v10.md` §21.  Threshold `1/n`, any
`n` (`n ≥ 3` where the unit-residue cases need it), so every statement applies at order eight.

* `lonely_nbhd_of_strict` — an instant at which every reading has strict slack stays lonely for
  all readings near the given ones.
* `word_feasible_iff` — a lap word `m` has a clear instant iff
  `(m_i + 1/n) d_j ≤ (m_j + 1 − 1/n) d_i` for all `i, j` (the word cone).
* `word_cone_convex` — the word cone is convex.
* `word_survives_right` — along `a + t b` (from `t = 0`), a word feasible at `a` stays feasible for
  small `t ≥ 0` when every pair is either strict at `a` or has non-negative slope `F'_ij`.
* `mirror_clear`, `mirror_lower_upper` — for an integer reading, `θ ↦ 1 − θ` keeps the distance to
  the integers and sends a lower-edge position to an upper-edge one.
* `caseA_nbhd` — a unit class `u/n` with no reading at the upper residue `n − 1`: every reading
  stays clear at one fixed instant just after `u/n`, for all readings near the integer ones.
* `caseB_nbhd` — exactly one reading at residue `1`, one at `n − 1`, all others in `[2, n − 2]`:
  for all readings near the integer ones, one of the two lower-edge entries `K_a/(n d_a)`,
  `(n − 1) K_b/(n d_b)` is lonely (the mirror pair of the classes `1/n`, `(n − 1)/n`).
* `grid_nbhd` — integer speeds `v : Fin n → ℤ` distinct mod `n`, any subject `s`: for all real
  speed vectors near `v` the subject is lonely at some `θ > 0`.  The positive readings
  `|v_j − v_s|` put at most two readings at residues `±1` (`abs_pm_one`, distinctness); none at
  `n − 1` is case A with `u = 1`, none at `1` is case A with `u = n − 1`, one at each is case B.
  `grid_nbhd_all`: one neighbourhood serves every subject.

No `sorry`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.UnitResidueNbhd

open Filter Topology LRC.SpecN.OrderFourWords LRC.SpecN.UnitResidueWalls

theorem circDist_add_intCast (x : ℝ) (k : ℤ) : circDist (x + k) = circDist x := by
  unfold circDist; rw [Int.fract_add_intCast]

theorem strict_clear_of_between {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (k : ℤ)
    (h1 : (k : ℝ) + (n : ℝ)⁻¹ < x) (h2 : x < (k : ℝ) + 1 - (n : ℝ)⁻¹) :
    (n : ℝ)⁻¹ < circDist x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hi : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  have hfl : ⌊x⌋ = k := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have hf : Int.fract x = x - k := by rw [← Int.self_sub_floor, hfl]
  unfold circDist
  rw [hf]
  apply lt_min <;> linarith

/-- **Interior instants survive.** -/
theorem lonely_nbhd_of_strict {n : ℕ} {ι : Type*} [Finite ι] (d : ι → ℝ) (θ : ℝ)
    (h : ∀ j, (n : ℝ)⁻¹ < circDist (d j * θ)) :
    ∀ᶠ d' in 𝓝 d, ∀ j, (n : ℝ)⁻¹ ≤ circDist (d' j * θ) := by
  rw [eventually_all]
  intro j
  have hc : ContinuousAt (fun d' : ι → ℝ => circDist (d' j * θ)) d :=
    (circDist_continuous.comp ((continuous_apply j).mul continuous_const)).continuousAt
  filter_upwards [continuousAt_const.eventually_lt hc (h j)] with d' hd' using hd'.le

/-- **The word cone.** -/
theorem word_feasible_iff {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ)
    (hd : ∀ j, 0 < d j) (m : ι → ℤ) :
    (∃ θ : ℝ, ∀ j, (m j : ℝ) + (n : ℝ)⁻¹ ≤ d j * θ ∧ d j * θ ≤ (m j : ℝ) + 1 - (n : ℝ)⁻¹) ↔
      ∀ i j, ((m i : ℝ) + (n : ℝ)⁻¹) * d j ≤ ((m j : ℝ) + 1 - (n : ℝ)⁻¹) * d i := by
  constructor
  · rintro ⟨θ, hθ⟩ i j
    calc ((m i : ℝ) + (n : ℝ)⁻¹) * d j ≤ (d i * θ) * d j :=
          mul_le_mul_of_nonneg_right (hθ i).1 (hd j).le
      _ = d i * (d j * θ) := by ring
      _ ≤ d i * ((m j : ℝ) + 1 - (n : ℝ)⁻¹) := mul_le_mul_of_nonneg_left (hθ j).2 (hd i).le
      _ = ((m j : ℝ) + 1 - (n : ℝ)⁻¹) * d i := by ring
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => ((m j : ℝ) + (n : ℝ)⁻¹) / d j) Finset.univ_nonempty
    refine ⟨((m i : ℝ) + (n : ℝ)⁻¹) / d i, fun j => ⟨?_, ?_⟩⟩
    · have := hi j (Finset.mem_univ j)
      rw [div_le_iff₀ (hd j)] at this
      linarith [mul_comm (d j) (((m i : ℝ) + (n : ℝ)⁻¹) / d i)]
    · have e : d j * (((m i : ℝ) + (n : ℝ)⁻¹) / d i)
          = ((m i : ℝ) + (n : ℝ)⁻¹) * d j / d i := by ring
      rw [e, div_le_iff₀ (hd i)]
      exact h i j

/-- **The word cone is convex.** -/
theorem word_cone_convex {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (d d' : ι → ℝ)
    (hd : ∀ j, 0 < d j) (hd' : ∀ j, 0 < d' j) (m : ι → ℤ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hf : ∃ θ : ℝ, ∀ j, (m j : ℝ) + (n : ℝ)⁻¹ ≤ d j * θ ∧ d j * θ ≤ (m j : ℝ) + 1 - (n : ℝ)⁻¹)
    (hf' : ∃ θ : ℝ, ∀ j,
      (m j : ℝ) + (n : ℝ)⁻¹ ≤ d' j * θ ∧ d' j * θ ≤ (m j : ℝ) + 1 - (n : ℝ)⁻¹) :
    ∃ θ : ℝ, ∀ j, (m j : ℝ) + (n : ℝ)⁻¹ ≤ ((1 - t) * d j + t * d' j) * θ ∧
      ((1 - t) * d j + t * d' j) * θ ≤ (m j : ℝ) + 1 - (n : ℝ)⁻¹ := by
  have hpos : ∀ j, 0 < (1 - t) * d j + t * d' j := by
    intro j
    rcases eq_or_lt_of_le h1 with h | h
    · subst h; simp [hd' j]
    · have : 0 < 1 - t := by linarith
      nlinarith [hd j, hd' j]
  have A := (word_feasible_iff d hd m).mp hf
  have B := (word_feasible_iff d' hd' m).mp hf'
  apply (word_feasible_iff _ hpos m).mpr
  intro i j
  have hA := mul_le_mul_of_nonneg_left (A i j) (by linarith : (0 : ℝ) ≤ 1 - t)
  have hB := mul_le_mul_of_nonneg_left (B i j) h0
  nlinarith [hA, hB]

/-- **Singleton survival along a straight path.**  `F_ij(t) = (m_j + 1 − 1/n) d_i(t) −
(m_i + 1/n) d_j(t)` with `d(t) = a + t b`: if every pair is non-negative at `0` and either
strict there or of non-negative slope, the word stays feasible for all small `t ≥ 0`. -/
theorem word_survives_right {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ)
    (ha : ∀ j, 0 < a j) (m : ι → ℤ)
    (h : ∀ i j, 0 ≤ ((m j : ℝ) + 1 - (n : ℝ)⁻¹) * a i - ((m i : ℝ) + (n : ℝ)⁻¹) * a j ∧
      (0 < ((m j : ℝ) + 1 - (n : ℝ)⁻¹) * a i - ((m i : ℝ) + (n : ℝ)⁻¹) * a j ∨
       0 ≤ ((m j : ℝ) + 1 - (n : ℝ)⁻¹) * b i - ((m i : ℝ) + (n : ℝ)⁻¹) * b j)) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∃ θ : ℝ, ∀ j, (m j : ℝ) + (n : ℝ)⁻¹ ≤ (a j + t * b j) * θ ∧
      (a j + t * b j) * θ ≤ (m j : ℝ) + 1 - (n : ℝ)⁻¹ := by
  have hpos0 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < a j + t * b j := by
    rw [eventually_all]; intro j
    have hc : ContinuousAt (fun t : ℝ => a j + t * b j) 0 := by fun_prop
    have h0 : (0 : ℝ) < (fun t : ℝ => a j + t * b j) 0 := by simp only [zero_mul, add_zero]; exact ha j
    exact hc.eventually (eventually_gt_nhds h0)
  have hpos : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ j, 0 < a j + t * b j := nhdsWithin_le_nhds hpos0
  have hpair : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i j,
      ((m i : ℝ) + (n : ℝ)⁻¹) * (a j + t * b j) ≤ ((m j : ℝ) + 1 - (n : ℝ)⁻¹) * (a i + t * b i) := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    rcases (h i j).2 with hs | hs
    · have hc : ContinuousAt (fun t : ℝ => ((m j : ℝ) + 1 - (n : ℝ)⁻¹) * (a i + t * b i) -
          ((m i : ℝ) + (n : ℝ)⁻¹) * (a j + t * b j)) 0 := by fun_prop
      have h0 : (0 : ℝ) < (fun t : ℝ => ((m j : ℝ) + 1 - (n : ℝ)⁻¹) * (a i + t * b i) -
          ((m i : ℝ) + (n : ℝ)⁻¹) * (a j + t * b j)) 0 := by
        simp only [zero_mul, add_zero]; exact hs
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ((m i : ℝ) + (n : ℝ)⁻¹) * (a j + t * b j) ≤
          ((m j : ℝ) + 1 - (n : ℝ)⁻¹) * (a i + t * b i) := by
        filter_upwards [hc.eventually (eventually_gt_nhds h0)] with t ht
        linarith
      exact nhdsWithin_le_nhds hev
    · apply eventually_nhdsWithin_of_forall
      intro t ht
      have ht' : (0 : ℝ) ≤ t := ht
      nlinarith [(h i j).1, mul_nonneg ht' hs]
  filter_upwards [hpos, hpair] with t hp hq
  exact (word_feasible_iff _ hp m).mpr hq

/-- **Mirror, distance.** -/
theorem mirror_clear (K : ℤ) (θ : ℝ) : circDist ((K : ℝ) * (1 - θ)) = circDist ((K : ℝ) * θ) := by
  have e : (K : ℝ) * (1 - θ) = -((K : ℝ) * θ) + K := by ring
  rw [e, circDist_add_intCast, circDist.symm_neg]

/-- **Mirror, edges.**  A lower-edge position at `θ` is an upper-edge position at `1 − θ`. -/
theorem mirror_lower_upper {n : ℕ} (K m : ℤ) (θ : ℝ) (h : (K : ℝ) * θ = m + (n : ℝ)⁻¹) :
    (K : ℝ) * (1 - θ) = ((K - m - 1 : ℤ) : ℝ) + (1 - (n : ℝ)⁻¹) := by
  push_cast; linarith

/-- An integer `z = n q + r` over `n`. -/
theorem div_n_split {n : ℕ} (hn : 1 ≤ n) (z q r : ℤ) (hz : z = n * q + r) :
    (z : ℝ) / n = q + (r : ℝ) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [hz]; push_cast; field_simp

/-- A residue in `[2, n − 2]` is strictly inside the band. -/
theorem strict_band_of_res {n : ℕ} (hn : 3 ≤ n) (z q r : ℤ) (hz : z = n * q + r) (h2 : 2 ≤ r)
    (h3 : r ≤ n - 2) :
    (q : ℝ) + (n : ℝ)⁻¹ < (z : ℝ) / n ∧ (z : ℝ) / n < (q : ℝ) + 1 - (n : ℝ)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_n_split (by omega) z q r hz]
  have h2' : (2 : ℝ) ≤ r := by exact_mod_cast h2
  have h3' : (r : ℝ) ≤ n - 2 := by
    have := (Int.cast_le (R := ℝ)).mpr h3; push_cast at this; linarith
  have e1 : (n : ℝ)⁻¹ < (r : ℝ) / n := by
    rw [lt_div_iff₀ hn0, inv_mul_cancel₀ hn0.ne']; linarith
  have e2 : (r : ℝ) / n < 1 - (n : ℝ)⁻¹ := by
    rw [div_lt_iff₀ hn0, sub_mul, inv_mul_cancel₀ hn0.ne']; linarith
  constructor <;> linarith

/-- **Case A: a unit class with no upper pinner.** -/
theorem caseA_nbhd {n : ℕ} (hn : 3 ≤ n) {ι : Type*} [Finite ι] (K : ι → ℤ)
    (u M : ℤ) (hu : 0 ≤ u) (hM0 : 0 < M) (hK : ∀ j, 0 < K j) (hM : ∀ j, K j ≤ M)
    (hr1 : ∀ j, 1 ≤ (u * K j) % n) (hr2 : ∀ j, (u * K j) % n ≤ n - 2) :
    ∀ᶠ d in 𝓝 (fun j => (K j : ℝ)), ∃ θ : ℝ, 0 < θ ∧ ∀ j, (n : ℝ)⁻¹ ≤ circDist (d j * θ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  set θ : ℝ := (u : ℝ) / n + 1 / (2 * (n : ℝ) ^ 2 * M) with hθdef
  have hθ : 0 < θ := by
    have : (0 : ℝ) ≤ (u : ℝ) / n := div_nonneg (by exact_mod_cast hu) hn0.le
    have : (0 : ℝ) < 1 / (2 * (n : ℝ) ^ 2 * M) := by positivity
    linarith
  have hstrict : ∀ j, (n : ℝ)⁻¹ < circDist ((K j : ℝ) * θ) := by
    intro j
    set r := (u * K j) % n
    set q := (u * K j) / n
    have hqr : u * K j = n * q + r := (Int.mul_ediv_add_emod (u * K j) n).symm
    have hKj : (0 : ℝ) < K j := by exact_mod_cast hK j
    have hKM : (K j : ℝ) ≤ M := by exact_mod_cast hM j
    set δ : ℝ := (K j : ℝ) / (2 * (n : ℝ) ^ 2 * M)
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < (n : ℝ)⁻¹ := by
      rw [div_lt_iff₀ (by positivity)]
      have : (n : ℝ)⁻¹ * (2 * (n : ℝ) ^ 2 * M) = 2 * n * M := by field_simp
      rw [this]
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have e : (K j : ℝ) * θ = ((u * K j : ℤ) : ℝ) / n + δ := by
      simp only [hθdef, δ]; push_cast; ring
    rw [e, div_n_split (by omega) _ q r hqr]
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1 j
    have hr2' : (r : ℝ) ≤ n - 2 := by
      have := (Int.cast_le (R := ℝ)).mpr (hr2 j); push_cast at this; linarith
    have e1 : (n : ℝ)⁻¹ ≤ (r : ℝ) / n := by
      rw [le_div_iff₀ hn0, inv_mul_cancel₀ hn0.ne']; exact hr1'
    have e2 : (r : ℝ) / n ≤ 1 - 2 * (n : ℝ)⁻¹ := by
      rw [div_le_iff₀ hn0, sub_mul, mul_assoc, inv_mul_cancel₀ hn0.ne']; linarith
    apply strict_clear_of_between (by omega) q <;> linarith
  exact (lonely_nbhd_of_strict _ θ hstrict).mono (fun d hd => ⟨θ, hθ, hd⟩)

/-- A position `d_k · (c / d_a)` near a strict band value stays in the open band. -/
theorem ev_band {ι : Type*} (x : ι → ℝ) (k a : ι) (c lo hi : ℝ) (hxa : x a ≠ 0)
    (h1 : lo < x k * (c / x a)) (h2 : x k * (c / x a) < hi) :
    ∀ᶠ d in 𝓝 x, lo < d k * (c / d a) ∧ d k * (c / d a) < hi := by
  have hc : ContinuousAt (fun d : ι → ℝ => d k * (c / d a)) x :=
    ((continuous_apply k).continuousAt).mul
      (continuousAt_const.div (continuous_apply a).continuousAt hxa)
  exact (continuousAt_const.eventually_lt hc h1).and (hc.eventually_lt continuousAt_const h2)

/-- **Case B: the mirror pair `1/n`, `(n − 1)/n`.** -/
theorem caseB_nbhd {n : ℕ} (hn : 3 ≤ n) {ι : Type*} [Finite ι] (K : ι → ℤ) (hK : ∀ j, 0 < K j)
    (a b : ι) (ha : K a % n = 1) (hb : K b % n = n - 1)
    (hk : ∀ k, k ≠ a → k ≠ b → 2 ≤ K k % n ∧ K k % n ≤ n - 2) :
    ∀ᶠ d in 𝓝 (fun j => (K j : ℝ)), ∃ θ : ℝ, 0 < θ ∧ ∀ j, (n : ℝ)⁻¹ ≤ circDist (d j * θ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hni : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hni3 : 3 * (n : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hn0]; exact hn3
  have hab : a ≠ b := by
    intro h; rw [h] at ha; rw [ha] at hb; omega
  have hKa' : K a = n * (K a / n) + 1 := by rw [← ha]; exact (Int.mul_ediv_add_emod (K a) n).symm
  have hKb' : K b = n * (K b / n) + (n - 1) := by
    rw [← hb]; exact (Int.mul_ediv_add_emod (K b) n).symm
  set qa' := K a / n
  set qb' := K b / n
  have hKa0 : (K a : ℝ) ≠ 0 := by exact_mod_cast (hK a).ne'
  have hKb0 : (K b : ℝ) ≠ 0 := by exact_mod_cast (hK b).ne'
  have hRa : (K a : ℝ) = n * qa' + 1 := by exact_mod_cast hKa'
  have hRb : (K b : ℝ) = n * qb' + (n - 1) := by exact_mod_cast hKb'
  have hcA : (K a : ℝ) / n = (qa' : ℝ) + (n : ℝ)⁻¹ := by
    rw [hRa]; field_simp
  have hcB : ((n : ℝ) - 1) * (K b : ℝ) / n
      = ((((n : ℤ) - 1) * qb' + n - 2 : ℤ) : ℝ) + (n : ℝ)⁻¹ := by
    rw [hRb]; push_cast; field_simp; ring
  set x : ι → ℝ := fun j => (K j : ℝ)
  have hx : ∀ j, (0 : ℝ) < x j := fun j => by simp only [x]; exact_mod_cast hK j
  set cA : ℝ := (K a : ℝ) / n
  set cB : ℝ := ((n : ℝ) - 1) * (K b : ℝ) / n
  -- residue decompositions
  -- positivity near x
  have hposA : ∀ᶠ d in 𝓝 x, 0 < d a :=
    continuousAt_const.eventually_lt (continuous_apply a).continuousAt (hx a)
  have hposB : ∀ᶠ d in 𝓝 x, 0 < d b :=
    continuousAt_const.eventually_lt (continuous_apply b).continuousAt (hx b)
  -- the other readings at both instants
  have hothers : ∀ᶠ d in 𝓝 x, ∀ k, k ≠ a → k ≠ b →
      (n : ℝ)⁻¹ ≤ circDist (d k * (cA / d a)) ∧ (n : ℝ)⁻¹ ≤ circDist (d k * (cB / d b)) := by
    rw [eventually_all]; intro k
    by_cases hka : k = a
    · exact Eventually.of_forall (fun _ h => absurd hka h)
    by_cases hkb : k = b
    · exact Eventually.of_forall (fun _ _ h => absurd hkb h)
    obtain ⟨r2, r3⟩ := hk k hka hkb
    set qk := K k / n
    set rk := K k % n
    have hKk : K k = n * qk + rk := (Int.mul_ediv_add_emod (K k) n).symm
    have bA := strict_band_of_res hn (K k) qk rk hKk r2 r3
    have hKk' : ((n : ℤ) - 1) * K k = n * (K k - qk - 1) + (n - rk) := by rw [hKk]; ring
    have bB := strict_band_of_res hn (((n : ℤ) - 1) * K k) (K k - qk - 1) (n - rk) hKk'
      (by omega) (by omega)
    have vA : x k * (cA / x a) = (K k : ℝ) / n := by
      simp only [x, cA]; field_simp
    have vB : x k * (cB / x b) = ((((n : ℤ) - 1) * K k : ℤ) : ℝ) / n := by
      simp only [x, cB]; push_cast; field_simp
    have eA := ev_band x k a cA _ _ (hx a).ne' (by rw [vA]; exact bA.1) (by rw [vA]; exact bA.2)
    have eB := ev_band x k b cB _ _ (hx b).ne' (by rw [vB]; exact bB.1) (by rw [vB]; exact bB.2)
    filter_upwards [eA, eB] with d hA hB
    intro _ _
    exact ⟨clear_of_between_n (by omega) qk hA.1.le hA.2.le,
      clear_of_between_n (by omega) (K k - qk - 1) hB.1.le hB.2.le⟩
  -- reading b at the first instant, reading a at the second: lower sides
  have vbA : x b * (cA / x a) = (qb' : ℝ) + 1 - (n : ℝ)⁻¹ := by
    simp only [x, cA]
    rw [show (K b : ℝ) * ((K a : ℝ) / n / (K a : ℝ)) = (K b : ℝ) / n by field_simp, hRb]
    field_simp; ring
  have vaB : x a * (cB / x b) = ((K a - qa' - 1 : ℤ) : ℝ) + 1 - (n : ℝ)⁻¹ := by
    simp only [x, cB]
    rw [show (K a : ℝ) * (((n : ℝ) - 1) * (K b : ℝ) / n / (K b : ℝ))
        = ((n : ℝ) - 1) * (K a : ℝ) / n by field_simp]
    push_cast; rw [hRa]; field_simp; ring
  have ebA := ev_band x b a cA ((qb' : ℝ) + (n : ℝ)⁻¹) ((qb' : ℝ) + 2) (hx a).ne'
    (by rw [vbA]; linarith) (by rw [vbA]; linarith)
  have eaB := ev_band x a b cB (((K a - qa' - 1 : ℤ) : ℝ) + (n : ℝ)⁻¹)
    (((K a - qa' - 1 : ℤ) : ℝ) + 2) (hx b).ne' (by rw [vaB]; linarith) (by rw [vaB]; linarith)
  filter_upwards [hposA, hposB, hothers, ebA, eaB] with d hda hdb hoth hbA haB
  by_cases hcmp : (K a : ℝ) * d b ≤ (K b : ℝ) * d a
  · refine ⟨cA / d a, div_pos (div_pos (by exact_mod_cast hK a) hn0) hda, fun j => ?_⟩
    by_cases hja : j = a
    · subst hja
      have e : d j * (cA / d j) = (qa' : ℝ) + (n : ℝ)⁻¹ := by
        rw [mul_div_cancel₀ cA hda.ne']; exact hcA
      rw [e]; exact clear_of_between_n (by omega) qa' le_rfl (by linarith)
    by_cases hjb : j = b
    · subst hjb
      apply clear_of_between_n (by omega) qb' hbA.1.le
      have : d j * (cA / d a) ≤ (K j : ℝ) / n := by
        simp only [cA]
        rw [show d j * ((K a : ℝ) / n / d a) = ((K a : ℝ) * d j) / (n * d a) by field_simp]
        rw [div_le_div_iff₀ (mul_pos hn0 hda) hn0]
        nlinarith
      have e : (K j : ℝ) / n = (qb' : ℝ) + 1 - (n : ℝ)⁻¹ := by
        rw [hRb]; field_simp; ring
      linarith
    exact (hoth j hja hjb).1
  · push Not at hcmp
    have hKb0 : (0 : ℝ) < K b := by exact_mod_cast hK b
    refine ⟨cB / d b, div_pos (div_pos (mul_pos (by linarith) hKb0) hn0) hdb, fun j => ?_⟩
    by_cases hjb : j = b
    · subst hjb
      have e : d j * (cB / d j) = (((n : ℤ) - 1) * qb' + n - 2 : ℤ) + (n : ℝ)⁻¹ := by
        rw [mul_div_cancel₀ cB hdb.ne']; exact hcB
      rw [e]; exact clear_of_between_n (by omega) _ le_rfl (by linarith)
    by_cases hja : j = a
    · subst hja
      apply clear_of_between_n (by omega) (K j - qa' - 1) haB.1.le
      have : d j * (cB / d b) ≤ ((n : ℝ) - 1) * (K j : ℝ) / n := by
        simp only [cB]
        rw [show d j * (((n : ℝ) - 1) * (K b : ℝ) / n / d b)
            = ((n : ℝ) - 1) * ((K b : ℝ) * d j) / (n * d b) by field_simp]
        rw [div_le_div_iff₀ (mul_pos hn0 hdb) hn0]
        have h1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hcmp.le h1]
      have e : ((n : ℝ) - 1) * (K j : ℝ) / n = ((K j - qa' - 1 : ℤ) : ℝ) + 1 - (n : ℝ)⁻¹ := by
        push_cast; rw [hRa]; field_simp; ring
      linarith
    exact (hoth j hja hjb).2

/-- `(−y) mod n = n − (y mod n)` when `n ∤ y`. -/
theorem neg_emod_of_ne {n : ℤ} (hn : 0 < n) (y : ℤ) (hy : y % n ≠ 0) :
    (-y) % n = n - y % n := by
  have h0 := Int.emod_nonneg y hn.ne'
  have h1 := Int.emod_lt_of_pos y hn
  have hq := Int.mul_ediv_add_emod y n
  have e : -y = (n - y % n) + n * (-(y / n) - 1) := by linear_combination hq
  rw [e, Int.add_mul_emod_self_left]
  generalize y % n = r at *
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- `((n − 1) K) mod n = n − (K mod n)` when `n ∤ K`. -/
theorem pred_mul_emod {n : ℤ} (hn : 0 < n) (K : ℤ) (hK : K % n ≠ 0) :
    ((n - 1) * K) % n = n - K % n := by
  rw [show (n - 1) * K = -K + n * K by ring, Int.add_mul_emod_self_left, neg_emod_of_ne hn K hK]

/-- A reading whose absolute value sits at residue `±1` sits at residue `±1` itself. -/
theorem abs_pm_one {n : ℤ} (hn : 3 ≤ n) (x : ℤ) (h : |x| % n = 1 ∨ |x| % n = n - 1) :
    x % n = 1 ∨ x % n = n - 1 := by
  rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩
  · rwa [hx] at h
  · rw [hx] at h
    have hne : (-x) % n ≠ 0 := by rcases h with h | h <;> omega
    have e := neg_emod_of_ne (by omega) (-x) hne
    rw [neg_neg] at e
    rw [e]
    generalize (-x) % n = r at *
    omega

/-- **Every subject at an integer grid, speeds distinct mod `n`, stays lonely for all real speeds
near the grid.**  The positive readings `|v_j − v_s|` put at most two readings at residues `±1`;
neither present at `n − 1` is case A with `u = 1`, none at `1` is case A with `u = n − 1`, one
at each is case B. -/
theorem grid_nbhd {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℤ)
    (hv : ∀ i j, i ≠ j → ¬ (n : ℤ) ∣ (v i - v j)) (s : Fin n) :
    ∀ᶠ w in 𝓝 (fun j => (v j : ℝ)), ∃ θ : ℝ, 0 < θ ∧
      ∀ j, j ≠ s → (n : ℝ)⁻¹ ≤ circDist ((w j - w s) * θ) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
  let ι := {j : Fin n // j ≠ s}
  let K : ι → ℤ := fun j => |v j.1 - v s|
  have hnz : ∀ j : ι, K j % n ≠ 0 := fun j h =>
    hv j.1 s j.2 ((dvd_abs _ _).mp (Int.dvd_of_emod_eq_zero h))
  have hK : ∀ j : ι, 0 < K j := fun j =>
    abs_pos.mpr (fun h => hv j.1 s j.2 (by rw [h]; exact dvd_zero _))
  have hr0 : ∀ j : ι, 0 ≤ K j % n := fun j => Int.emod_nonneg _ hn'.ne'
  have hrn : ∀ j : ι, K j % n < n := fun j => Int.emod_lt_of_pos _ hn'
  have pair : ∀ a b : ι, a ≠ b → (v a.1 - v s) % n = (v b.1 - v s) % n → False := by
    intro a b hab h
    apply hv a.1 b.1 (fun e => hab (Subtype.ext e))
    have := Int.ModEq.dvd (show Int.ModEq n (v b.1 - v s) (v a.1 - v s) from h.symm)
    rwa [sub_sub_sub_cancel_right] at this
  have three : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k →
      (K i % n = 1 ∨ K i % n = n - 1) → (K j % n = 1 ∨ K j % n = n - 1) →
      (K k % n = 1 ∨ K k % n = n - 1) → False := by
    intro i j k hij hik hjk hi hj hk
    rcases abs_pm_one hn3 _ hi with h1 | h1 <;> rcases abs_pm_one hn3 _ hj with h2 | h2 <;>
      rcases abs_pm_one hn3 _ hk with h3 | h3 <;>
      first
        | exact pair i j hij (h1.trans h2.symm)
        | exact pair i k hik (h1.trans h3.symm)
        | exact pair j k hjk (h2.trans h3.symm)
  set M : ℤ := 1 + ∑ j, K j with hMdef
  have hsum : 0 ≤ ∑ j, K j := Finset.sum_nonneg (fun j _ => (hK j).le)
  have hM0 : 0 < M := by omega
  have hM : ∀ j, K j ≤ M := fun j => by
    have := Finset.single_le_sum (f := K) (fun j _ => (hK j).le) (Finset.mem_univ j)
    omega
  have hev : ∀ᶠ d in 𝓝 (fun j : ι => (K j : ℝ)), ∃ θ : ℝ, 0 < θ ∧
      ∀ j, (n : ℝ)⁻¹ ≤ circDist (d j * θ) := by
    by_cases hm : ∃ b : ι, K b % n = n - 1
    · by_cases h1 : ∃ a : ι, K a % n = 1
      · obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := hm
        have hab : a ≠ b := fun e => by rw [e] at ha; omega
        apply caseB_nbhd hn K hK a b ha hb
        intro k hka hkb
        have n1 : K k % n ≠ 1 := fun e => three k a b hka hkb hab (Or.inl e) (Or.inl ha) (Or.inr hb)
        have n2 : K k % n ≠ n - 1 := fun e =>
          three k a b hka hkb hab (Or.inr e) (Or.inl ha) (Or.inr hb)
        have := hnz k; have := hr0 k; have := hrn k
        omega
      · push Not at h1
        refine caseA_nbhd hn K (n - 1) M (by omega) hM0 hK hM (fun j => ?_) (fun j => ?_) <;>
          rw [pred_mul_emod hn' _ (hnz j)] <;>
          · have := h1 j; have := hnz j; have := hr0 j; have := hrn j
            omega
    · push Not at hm
      refine caseA_nbhd hn K 1 M (by omega) hM0 hK hM (fun j => ?_) (fun j => ?_) <;>
        rw [one_mul] <;>
        · have := hm j; have := hnz j; have := hr0 j; have := hrn j
          omega
  have hcont : ContinuousAt (fun w : Fin n → ℝ => fun j : ι => |w j.1 - w s|)
      (fun j => (v j : ℝ)) :=
    (continuous_pi (fun j => ((continuous_apply j.1).sub (continuous_apply s)).abs)).continuousAt
  have hval : (fun j : ι => |(v j.1 : ℝ) - v s|) = (fun j : ι => (K j : ℝ)) := by
    funext j; simp [K, Int.cast_abs]
  rw [← hval] at hev
  filter_upwards [hcont.eventually hev] with w hw
  obtain ⟨θ, hθ, h⟩ := hw
  refine ⟨θ, hθ, fun j hj => ?_⟩
  have hj' := h ⟨j, hj⟩
  simp only at hj'
  rcases abs_cases (w j - w s) with ⟨e, -⟩ | ⟨e, -⟩
  · rwa [e] at hj'
  · rwa [e, neg_mul, circDist.symm_neg] at hj'

/-- **All subjects at once.**  One neighbourhood of the grid on which every runner is lonely. -/
theorem grid_nbhd_all {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℤ)
    (hv : ∀ i j, i ≠ j → ¬ (n : ℤ) ∣ (v i - v j)) :
    ∀ᶠ w in 𝓝 (fun j => (v j : ℝ)), ∀ s : Fin n, ∃ θ : ℝ, 0 < θ ∧
      ∀ j, j ≠ s → (n : ℝ)⁻¹ ≤ circDist ((w j - w s) * θ) :=
  eventually_all.mpr (fun s => grid_nbhd hn v hv s)

end LRC.SpecN.UnitResidueNbhd
