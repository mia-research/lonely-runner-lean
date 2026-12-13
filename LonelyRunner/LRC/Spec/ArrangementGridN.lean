import LonelyRunner.LRC.Spec.DoorsN
import LonelyRunner.LRC.Spec.UnitResidueWallsN

/-!
# Arrangement, grid proximity and displacement (general order `n`)

The owner's reduction (2026-12-13), stated in the form of `LonelyRunnerAtN`:

1. **Chamber.**  Labelling by speed: it suffices to treat strictly increasing arrangements with
   positive speeds (`chamber`), and one strictly increasing labelling exists per arrangement
   (`chamber_unique`).  A runner pushed past a neighbour is relabelled, not new.
2. **Proximity.**  Two independent means: the scale is free (`lon_scale`, with `lon_shift`
   for translation) and each class mod `n` is unbounded (`residue_round`).  Every strictly
   increasing arrangement is `h·a + η` with `a` strictly increasing, pairwise distinct mod `n`,
   `0 ≤ η < n·h`, for every small `h` (`proximity`).  At a grid every runner is lonely at
   `u/(n h)` (`affine_grid_global`).
3. **Displacement.**  `displaced_static`: the grid's instant survives offsets within the slack
   of each pair; pairs whose phase is `±1/n` have slack `0`.  `GridDisplacement n δ` is the
   owed statement for offsets up to `δ` grid units; `reduction` proves it implies the
   conjecture at `δ = n`, the radius `proximity` delivers, and `gridDisplacement_of_lr` proves
   the converse, so at `δ = n` the two are equivalent.  Content beyond the target needs a
   smaller `δ` with a proximity lemma to match.
-/

namespace LRC.SpecN.ArrangementGrid

open LRC.SpecN LRC.SpecN.UnitResidueWalls

/-- Runner `k` of `v` is lonely at `t`, in the form used by `LonelyRunnerAtN`. -/
def Lon (n : ℕ) (v : Fin n → ℝ) (k : Fin n) (t : ℝ) : Prop :=
  ∀ i : Fin n, i ≠ k → (n : ℝ)⁻¹ ≤ circDist (v i * t - v k * t)

/-! ## 1. Invariances -/

theorem lon_shift {n : ℕ} (v : Fin n → ℝ) (c : ℝ) (k : Fin n) (t : ℝ) :
    Lon n (fun i => v i + c) k t ↔ Lon n v k t := by
  unfold Lon
  have e : ∀ i, (v i + c) * t - (v k + c) * t = v i * t - v k * t := fun i => by ring
  simp only [e]

theorem lon_scale {n : ℕ} (v : Fin n → ℝ) {l : ℝ} (hl : l ≠ 0) (k : Fin n) (t : ℝ) :
    Lon n (fun i => l * v i) k (t / l) ↔ Lon n v k t := by
  unfold Lon
  have e : ∀ i, l * v i * (t / l) - l * v k * (t / l) = v i * t - v k * t := fun i => by
    field_simp
  simp only [e]

/-! ## 2. Chamber -/

/-- **Chamber reduction.**  Strictly increasing arrangements with positive speeds suffice. -/
theorem chamber {n : ℕ}
    (H : ∀ w : Fin n → ℝ, StrictMono w → (∀ i, 0 < w i) → ∀ k, ∃ t, 0 < t ∧ Lon n w k t) :
    LonelyRunnerAtN n := by
  classical
  intro v hinj k
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k, Finset.mem_univ _⟩
  set m := Finset.univ.inf' hne v
  set v' : Fin n → ℝ := fun i => v i + (1 - m)
  have hv'pos : ∀ i, 0 < v' i := fun i => by
    have : m ≤ v i := Finset.inf'_le _ (Finset.mem_univ i)
    simp only [v']; linarith
  have hinj' : Function.Injective v' := fun i j h => hinj (by simpa [v'] using h)
  set s := Finset.univ.image v'
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injective _ hinj']; simp
  set e := s.orderEmbOfFin hcard
  have hmem : ∀ i, v' i ∈ s := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hrange : ∀ x ∈ s, ∃ j, e j = x := fun x hx => by
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  have hwpos : ∀ j, 0 < e j := fun j => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem s hcard j)
    rw [← hi]; exact hv'pos i
  obtain ⟨k', hk'⟩ := hrange _ (hmem k)
  obtain ⟨t, ht, hl⟩ := H e e.strictMono hwpos k'
  refine ⟨t, ht, fun i hik => ?_⟩
  obtain ⟨i', hi'⟩ := hrange _ (hmem i)
  have hne' : i' ≠ k' := fun h => hik (hinj' (by rw [← hi', ← hk', h]))
  have := hl i' hne'
  rw [hi', hk'] at this
  have e2 : v' i * t - v' k * t = v i * t - v k * t := by simp only [v']; ring
  rwa [e2] at this

/-- One strictly increasing labelling per arrangement: two with the same speeds agree. -/
theorem chamber_unique {n : ℕ} {w w' : Fin n → ℝ} (hw : StrictMono w) (hw' : StrictMono w')
    (h : Set.range w = Set.range w') : w = w' :=
  (hw.range_inj hw').mp h

/-! ## 3. Proximity -/

/-- Every real lies within `[a, a + n)` of an integer `a` in any prescribed class mod `n`. -/
theorem residue_round {n : ℕ} (hn : 0 < n) (x : ℝ) (r : ℤ) :
    ∃ a : ℤ, (n : ℤ) ∣ a - r ∧ (a : ℝ) ≤ x ∧ x < a + n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set f := ⌊(x - r) / n⌋
  refine ⟨n * f + r, ⟨f, by ring⟩, ?_, ?_⟩
  · have h1 : (f : ℝ) ≤ (x - r) / n := Int.floor_le _
    have : (n : ℝ) * f ≤ x - r := by rw [le_div_iff₀ hnR] at h1; linarith
    push_cast; linarith
  · have h1 : (x - r) / n < f + 1 := Int.lt_floor_add_one _
    have : x - r < (n : ℝ) * (f + 1) := by rw [div_lt_iff₀ hnR] at h1; linarith
    push_cast; linarith

/-- **Grid proximity at scale `h`, residues prescribed.**  Offsets lie in `[0, n h)`. -/
theorem grid_near {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (ρ : Fin n → ℤ) {h : ℝ} (hh : 0 < h) :
    ∃ a : Fin n → ℤ, (∀ i, (n : ℤ) ∣ a i - ρ i) ∧ ∀ i, h * a i ≤ v i ∧ v i < h * a i + n * h := by
  choose a ha using fun i => residue_round hn (v i / h) (ρ i)
  refine ⟨a, fun i => (ha i).1, fun i => ⟨?_, ?_⟩⟩
  · have := (ha i).2.1; rw [le_div_iff₀ hh] at this; linarith
  · have := (ha i).2.2; rw [div_lt_iff₀ hh] at this; linarith

/-- The pattern `ρ i = i` is pairwise distinct mod `n`. -/
theorem fin_residues_distinct {n : ℕ} {a : Fin n → ℤ} (ha : ∀ i, (n : ℤ) ∣ a i - (i : ℕ))
    (i j : Fin n) (hij : i ≠ j) : ¬ (n : ℤ) ∣ a i - a j := by
  intro hd
  have h2 : (n : ℤ) ∣ ((i : ℕ) : ℤ) - (j : ℕ) := by
    have := dvd_sub hd (dvd_sub (ha i) (ha j))
    have e : a i - a j - ((a i - (i : ℕ)) - (a j - (j : ℕ))) = ((i : ℕ) : ℤ) - (j : ℕ) := by ring
    rwa [e] at this
  have hi := i.isLt; have hj := j.isLt
  have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  obtain ⟨c, hc⟩ := h2
  rcases lt_trichotomy c 0 with h | h | h
  · have : (n : ℤ) * c ≤ -n := by nlinarith
    omega
  · subst h; omega
  · have : (n : ℤ) ≤ n * c := by nlinarith
    omega

/-- **Proximity.**  Every strictly increasing arrangement is `h·a + η` with `a` strictly
increasing and pairwise distinct mod `n`, and `0 ≤ η i < n h`, for some `h ∈ (0, ε)`. -/
theorem proximity {n : ℕ} (hn : 0 < n) {v : Fin n → ℝ} (hv : StrictMono v) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ h < ε ∧ ∃ a : Fin n → ℤ, StrictMono a ∧
      (∀ i j, i ≠ j → ¬ (n : ℤ) ∣ a i - a j) ∧
      ∀ i, 0 ≤ v i - h * a i ∧ v i - h * a i < n * h := by
  classical
  set S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  obtain ⟨g, hg, hgS⟩ : ∃ g : ℝ, 0 < g ∧ ∀ p ∈ S, g ≤ v p.2 - v p.1 := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, one_pos, by simp [hS]⟩
    · refine ⟨S.inf' hS (fun p => v p.2 - v p.1), ?_, fun p hp => Finset.inf'_le _ hp⟩
      rw [Finset.lt_inf'_iff]
      intro p hp
      have := hv (Finset.mem_filter.mp hp).2
      linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set h := min (ε / 2) (g / (2 * n))
  have hh : 0 < h := lt_min (by linarith) (by positivity)
  have hhε : h < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hng : n * h < g := by
    have : h ≤ g / (2 * n) := min_le_right _ _
    have : n * h ≤ n * (g / (2 * n)) := mul_le_mul_of_nonneg_left this hnR.le
    have e : (n : ℝ) * (g / (2 * n)) = g / 2 := by field_simp
    linarith
  obtain ⟨a, hres, hb⟩ := grid_near hn v (fun i => ((i : ℕ) : ℤ)) hh
  refine ⟨h, hh, hhε, a, ?_, fin_residues_distinct hres, fun i => ⟨by linarith [(hb i).1],
    by linarith [(hb i).2]⟩⟩
  intro i j hij
  have hgap := hgS (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  have h1 := (hb i).1; have h2 := (hb j).2
  have : h * (a i : ℝ) < h * a j := by simp only at hgap; linarith
  exact_mod_cast lt_of_mul_lt_mul_left this hh.le

/-! ## 4. Grid isolation and static displacement -/

theorem grid_phase {n : ℕ} (hn : 0 < n) {A h : ℝ} (hh : h ≠ 0) (a : Fin n → ℤ) (u : ℤ)
    (i k : Fin n) :
    (A + h * a i) * (u / (n * h)) - (A + h * a k) * (u / (n * h)) =
      (((a i - a k) * u : ℤ) : ℝ) / n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp; ring

/-- **φ(n) isolation of an affine grid.**  `A + h·a` with `a` pairwise distinct mod `n`:
every runner is lonely at `u/(n h)` for every `u` coprime to `n`. -/
theorem affine_grid_global {n : ℕ} (hn : 2 ≤ n) (A : ℝ) {h : ℝ} (hh : h ≠ 0) (a : Fin n → ℤ)
    (ha : ∀ i j, i ≠ j → ¬ (n : ℤ) ∣ a i - a j) {u : ℤ} (hu : IsCoprime u (n : ℤ)) (k : Fin n) :
    Lon n (fun i => A + h * a i) k (u / (n * h)) := by
  intro i hik
  rw [grid_phase (by omega) hh a u i k]
  apply clear_of_int_not_dvd hn
  intro hd
  exact ha i k hik (hu.symm.dvd_of_dvd_mul_right hd)

/-- **Static displacement.**  Offsets `η` keep the grid's instant `u/(n h)` for runner `k` when
each pair's drift is within that pair's slack `circDist(phase) − 1/n`.  Pairs whose phase is
`±1/n` have slack `0`. -/
theorem displaced_static {n : ℕ} (hn : 2 ≤ n) (A : ℝ) {h : ℝ} (hh : h ≠ 0) (a : Fin n → ℤ)
    (η : Fin n → ℝ) (u : ℤ) (k : Fin n)
    (hs : ∀ i, i ≠ k → |(η i - η k) * (u / (n * h))| ≤
      circDist ((((a i - a k) * u : ℤ) : ℝ) / n) - (n : ℝ)⁻¹) :
    Lon n (fun i => A + h * a i + η i) k (u / (n * h)) := by
  intro i hik
  have e : (A + h * a i + η i) * (u / (n * h)) - (A + h * a k + η k) * (u / (n * h)) =
      (((a i - a k) * u : ℤ) : ℝ) / n + (η i - η k) * (u / (n * h)) := by
    rw [← grid_phase (by omega) hh a u i k]; ring
  rw [e]
  have hL := circDist_lipschitz.dist_le_mul ((((a i - a k) * u : ℤ) : ℝ) / n +
    (η i - η k) * (u / (n * h))) ((((a i - a k) * u : ℤ) : ℝ) / n)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_left] at hL
  have := hs i hik
  have := (abs_le.mp hL).1
  linarith

/-! ## 5. The reduction -/

/-- **Owed: displacement up to `δ` grid units.**  Every strictly increasing arrangement
`h·a + η` with positive speeds, `a` pairwise distinct mod `n` and `0 ≤ η ≤ δ h` has every
runner lonely at some positive instant. -/
def GridDisplacement (n : ℕ) (δ : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ a : Fin n → ℤ, (∀ i j, i ≠ j → ¬ (n : ℤ) ∣ a i - a j) →
    ∀ η : Fin n → ℝ, (∀ i, 0 ≤ η i ∧ η i ≤ δ * h) →
      StrictMono (fun i => h * a i + η i) → (∀ i, 0 < h * a i + η i) →
        ∀ k, ∃ t, 0 < t ∧ Lon n (fun i => h * a i + η i) k t

/-- At `δ = 0` the arrangement is a grid and `affine_grid_global` settles it. -/
theorem gridDisplacement_zero {n : ℕ} (hn : 2 ≤ n) : GridDisplacement n 0 := by
  intro h hh a ha η hη _ _ k
  have hη0 : ∀ i, η i = 0 := fun i => le_antisymm (by simpa using (hη i).2) (hη i).1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨((1 : ℤ) : ℝ) / (n * h), by push_cast; positivity, ?_⟩
  have := affine_grid_global hn 0 hh.ne' a ha (u := 1) isCoprime_one_left k
  simpa [hη0] using this

/-- **Reduction.**  Chamber + proximity: displacement at the radius `proximity` delivers
(`δ = n`) gives the conjecture. -/
theorem reduction {n : ℕ} (hn : 0 < n) (H : GridDisplacement n n) : LonelyRunnerAtN n := by
  apply chamber
  intro w hw hpos k
  obtain ⟨h, hh, -, a, -, ha, hb⟩ := proximity hn hw one_pos
  have hw' : w = fun i => h * a i + (w i - h * a i) := by funext i; ring
  have hη : ∀ i, 0 ≤ w i - h * a i ∧ w i - h * a i ≤ n * h := fun i =>
    ⟨(hb i).1, (hb i).2.le⟩
  have hm : StrictMono (fun i => h * a i + (w i - h * a i)) := by
    intro i j hij; simp only [add_sub_cancel]; exact hw hij
  have hp : ∀ i, 0 < h * a i + (w i - h * a i) := fun i => by simp only [add_sub_cancel]; exact hpos i
  have := H h hh a ha (fun i => w i - h * a i) hη hm hp k
  rwa [← hw'] at this

/-- **Converse.**  The conjecture gives displacement at every radius, so at `δ = n`
`GridDisplacement` is equivalent to `LonelyRunnerAtN`. -/
theorem gridDisplacement_of_lr {n : ℕ} (H : LonelyRunnerAtN n) (δ : ℝ) : GridDisplacement n δ := by
  intro h _ a _ η _ hmono _ k
  exact H _ hmono.injective k

theorem reduction_iff {n : ℕ} (hn : 0 < n) : GridDisplacement n n ↔ LonelyRunnerAtN n :=
  ⟨reduction hn, fun H => gridDisplacement_of_lr H n⟩

/-! ## 6. Lap normal form

With `a_j = d_j / m` for a positive reading `m` (for instance `d_min`), a lonely instant is the
same thing as a lap count `k ≥ 0` and a phase `z ∈ [1/n, 1 − 1/n]` with every reading clear at
`k + z`.  The statement is an equivalent form of loneliness, not a step beyond it. -/

theorem lap_normal_form {n : ℕ} (hn0 : 0 < n) {ds : Finset ℝ} {m : ℝ} (hm : m ∈ ds) (hpos : 0 < m) :
    (∃ s, 0 < s ∧ ∀ d ∈ ds, (n : ℝ)⁻¹ ≤ circDist (d * s)) ↔
      ∃ k : ℕ, ∃ z : ℝ, (n : ℝ)⁻¹ ≤ z ∧ z ≤ 1 - (n : ℝ)⁻¹ ∧
        ∀ d ∈ ds, (n : ℝ)⁻¹ ≤ circDist (d / m * (k + z)) := by
  constructor
  · rintro ⟨s, hs, hl⟩
    have hx : 0 ≤ m * s := by positivity
    have hfr : Int.fract (m * s) = m * s - (⌊m * s⌋₊ : ℝ) := by
      rw [Int.fract, natCast_floor_eq_intCast_floor hx]
    have hm' := hl m hm
    unfold circDist at hm'
    refine ⟨⌊m * s⌋₊, m * s - ⌊m * s⌋₊, ?_, ?_, fun d hd => ?_⟩
    · rw [← hfr]; exact le_trans hm' (min_le_left _ _)
    · rw [← hfr]; linarith [le_trans hm' (min_le_right _ _)]
    · have e : d / m * ((⌊m * s⌋₊ : ℝ) + (m * s - ⌊m * s⌋₊)) = d * s := by
        field_simp; ring
      rw [e]; exact hl d hd
  · rintro ⟨k, z, hz1, -, hl⟩
    have hn : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    have hz : 0 < (k : ℝ) + z := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    refine ⟨(k + z) / m, div_pos hz hpos, fun d hd => ?_⟩
    have e : d * ((k + z) / m) = d / m * (k + z) := by ring
    rw [e]; exact hl d hd

/-! ## 7. Laps: no early separation, and the lap bound

Two runners whose speeds differ by `δ` are less than one slot `1/n` apart until `t = 1/(n δ)`.
So runner `k` is not lonely before `1/(n · d_min)` (`not_lon_before`, `lon_lap_ge`).  The owner's
proposal: separation then takes a proportionate number of laps, that is, isolation is located
within `K_n` laps of the closest runner (`LapBound n K`, owed).  `lapBound_lr`: it gives the
conjecture; `lapBound_ge`: any such `K` is at least `1/n`. -/

theorem circDist_le_abs' (x : ℝ) : circDist x ≤ |x| := by
  have := ConstructionN.circDist_le_abs_sub_int x 0
  simpa using this

/-- **No early isolation.**  If `|v i − v k| · t < 1/n` then runner `k` is not lonely at `t`. -/
theorem not_lon_before {n : ℕ} {v : Fin n → ℝ} {k i : Fin n} (hik : i ≠ k) {t : ℝ}
    (ht : 0 ≤ t) (hlt : |v i - v k| * t < (n : ℝ)⁻¹) : ¬ Lon n v k t := by
  intro hl
  have h1 := hl i hik
  have e : v i * t - v k * t = (v i - v k) * t := by ring
  rw [e] at h1
  have h2 := circDist_le_abs' ((v i - v k) * t)
  rw [abs_mul, abs_of_nonneg ht] at h2
  linarith

/-- At a lonely instant every reading has run at least `1/n` of a lap. -/
theorem lon_lap_ge {n : ℕ} {v : Fin n → ℝ} {k : Fin n} {t : ℝ} (ht : 0 ≤ t) (hl : Lon n v k t)
    (i : Fin n) (hik : i ≠ k) : (n : ℝ)⁻¹ ≤ |v i - v k| * t :=
  not_lt.mp fun h => not_lon_before hik ht h hl

/-- **Owed: the lap bound.**  Every runner is lonely within `K` laps of its closest runner:
some `t > 0` with `Lon`, and some other runner `i` with `|v i − v k| · t ≤ K` (the closest runner
then also satisfies it). -/
def LapBound (n : ℕ) (K : ℝ) : Prop :=
  ∀ v : Fin n → ℝ, Function.Injective v → ∀ k : Fin n,
    ∃ t, 0 < t ∧ Lon n v k t ∧ ∃ i, i ≠ k ∧ |v i - v k| * t ≤ K

theorem lapBound_lr {n : ℕ} {K : ℝ} (H : LapBound n K) : LonelyRunnerAtN n := by
  intro v hv k
  obtain ⟨t, ht, hl, -⟩ := H v hv k
  exact ⟨t, ht, hl⟩

theorem lapBound_ge {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (H : LapBound n K) : (n : ℝ)⁻¹ ≤ K := by
  have hv : Function.Injective (fun i : Fin n => ((i : ℕ) : ℝ)) := fun i j h =>
    Fin.ext (by simp only at h; exact_mod_cast h)
  obtain ⟨t, ht, hl, i, hik, hK⟩ := H _ hv ⟨0, by omega⟩
  exact le_trans (lon_lap_ge ht.le hl i hik) hK

/-! ## 8. Laps advance by mod-fraction ratios

In units of `d_min` with `R = n t d_min`, a reading `y` blocks at `R` in its lap `m` when
`|y R − n m| < 1`; it leaves that lap's zone at `(n m + 1)/y`.  A reading blocked at `R` in lap `m`
whose later exit (in its lap `l`) sets the landing gives a landing below `R · (n l + 1)/(n m − 1)`:
the advance is a ratio of zone boundaries `n l + 1` and `n m − 1` (`exit_lt_of_blocked`).  One
move within the same lap advances `R` by less than the factor `(n m + 1)/(n m − 1)`
(`move_factor`).  At order six the largest landing found (log E1072, E1073) is bounded this way
from two blocks: `e` blocked at `R = 1` in lap `1` and `c` blocked at `R = 19/e` in lap `2` give a
landing `25/c < (25 · 19)/(11 · 5) = 95/11` (`six_extreme_bound`). -/

/-- A reading blocked at `R > 0` in lap `m ≥ 1` exits at `(n l + 1)/y < R (n l + 1)/(n m − 1)`
for any later lap `l`. -/
theorem exit_lt_of_blocked {n m l : ℕ} {y R : ℝ} (hy : 0 < y) (hR : 0 < R)
    (hm : (1 : ℝ) < n * m) (hb : |y * R - n * m| < 1) :
    ((n : ℝ) * l + 1) / y < R * ((n : ℝ) * l + 1) / ((n : ℝ) * m - 1) := by
  have h1 : (n : ℝ) * m - 1 < y * R := by have := (abs_lt.mp hb).1; linarith
  have hd : (0 : ℝ) < (n : ℝ) * m - 1 := by linarith
  have hnl : (0 : ℝ) < (n : ℝ) * l + 1 := by positivity
  rw [div_lt_div_iff₀ hy hd]
  have := mul_lt_mul_of_pos_left h1 hnl
  nlinarith

/-- **Move factor.**  Exiting the zone it blocks in, a reading advances `R` by less than the factor
`(n m + 1)/(n m − 1)`. -/
theorem move_factor {n m : ℕ} {y R : ℝ} (hy : 0 < y) (hR : 0 < R)
    (hm : (1 : ℝ) < n * m) (hb : |y * R - n * m| < 1) :
    ((n : ℝ) * m + 1) / y < R * ((n : ℝ) * m + 1) / ((n : ℝ) * m - 1) := by
  have := exit_lt_of_blocked (l := m) hy hR hm hb
  exact this

/-- **The order-six extreme.**  `e` blocked at `R = 1` in lap `1` and `c` blocked at `R = 19/e`
in lap `2` give the landing `25/c` below `95/11`. -/
theorem six_extreme_bound {c e : ℝ} (hc : 0 < c) (he : |e * 1 - 6 * 1| < 1)
    (hcb : |c * (19 / e) - 6 * 2| < 1) : 25 / c < 95 / 11 := by
  have he5 : 5 < e := by have := (abs_lt.mp he).1; linarith
  have he0 : 0 < e := by linarith
  have h1 : 11 < c * (19 / e) := by have := (abs_lt.mp hcb).1; linarith
  have h2 : 11 * e < 19 * c := by
    have e2 : c * (19 / e) = 19 * c / e := by ring
    rw [e2, lt_div_iff₀ he0] at h1; linarith
  rw [div_lt_div_iff₀ hc (by norm_num)]
  nlinarith

/-! ## §9  Slot occupancy and doubling (E1075)

**Occupancy.**  The owner's grid rule (order eight, `DoubledSlotN`, `GridClassN`,
2026-09-27): at a grid instant a runner is clear unless another runner shares its slot.
Here at every order and for one subject: on the grid `A + h·a`, runner `k` is lonely at
`u/(n h)` (`u` coprime to `n`) exactly when no other runner has `a i ≡ a k (mod n)`.
`affine_grid_global` is the case where every slot is single.

**Doubling.**  If every reading of runner `k` sits exactly on the edge `±1/n` at `t`,
then at `2t` every reading is at distance exactly `2/n` (`n ≥ 4`): the subject is lonely
at `2t` with margin `1/n`. -/

theorem circDist_intCast_ag (m : ℤ) : circDist (m : ℝ) = 0 := by
  simp [circDist]

/-- **Occupancy at the grid instant.** -/
theorem occupancy_iff {n : ℕ} (hn : 2 ≤ n) (A : ℝ) {h : ℝ} (hh : h ≠ 0) (a : Fin n → ℤ)
    {u : ℤ} (hu : IsCoprime u (n : ℤ)) (k : Fin n) :
    Lon n (fun i => A + h * a i) k (u / (n * h)) ↔ ∀ i, i ≠ k → ¬ (n : ℤ) ∣ a i - a k := by
  constructor
  · intro hl i hik hd
    have h1 := hl i hik
    rw [grid_phase (by omega) hh a u i k] at h1
    obtain ⟨c, hc⟩ := hd
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have : ((((a i - a k) * u : ℤ) : ℝ) / n) = ((c * u : ℤ) : ℝ) := by
      rw [hc]; push_cast; field_simp
    rw [this, circDist_intCast_ag] at h1
    have : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
    linarith
  · intro ha i hik
    rw [grid_phase (by omega) hh a u i k]
    apply clear_of_int_not_dvd hn
    intro hd
    exact ha i hik (hu.symm.dvd_of_dvd_mul_right hd)

/-- A phase on the edge `±1/n` doubles to distance `2/n` (`n ≥ 4`). -/
theorem circDist_double_tight {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : circDist x = (n : ℝ)⁻¹) :
    circDist (2 * x) = 2 / n := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hinv : (n : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn4
  have hinv0 : 0 < (n : ℝ)⁻¹ := by positivity
  have h2n : (2 : ℝ) / n = 2 * (n : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  unfold circDist at hx ⊢
  set f := Int.fract x with hf
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  have hxe : x = (⌊x⌋ : ℝ) + f := by rw [hf, Int.floor_add_fract]
  rcases le_total f (1 - f) with hle | hle
  · rw [min_eq_left hle] at hx
    have hfr : Int.fract (2 * x) = 2 * (n : ℝ)⁻¹ := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, 2 * ⌊x⌋, ?_⟩
      push_cast; linarith
    rw [hfr, h2n, min_eq_left (by linarith)]
  · rw [min_eq_right hle] at hx
    have hfr : Int.fract (2 * x) = 1 - 2 * (n : ℝ)⁻¹ := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, 2 * ⌊x⌋ + 1, ?_⟩
      push_cast; linarith
    rw [hfr, h2n, min_eq_right (by linarith)]; ring

/-- **Doubling.**  Every reading on the edge at `t`: every reading at distance `2/n` at `2t`. -/
theorem doubling {n : ℕ} (hn : 4 ≤ n) {v : Fin n → ℝ} {k : Fin n} {t : ℝ}
    (ht : ∀ i, i ≠ k → circDist (v i * t - v k * t) = (n : ℝ)⁻¹) :
    ∀ i, i ≠ k → circDist (v i * (2 * t) - v k * (2 * t)) = 2 / n := by
  intro i hik
  have := circDist_double_tight hn (ht i hik)
  rw [show v i * (2 * t) - v k * (2 * t) = 2 * (v i * t - v k * t) by ring]
  exact this

/-- The doubled instant is lonely, with every reading `1/n` inside its clear band. -/
theorem doubling_lon {n : ℕ} (hn : 4 ≤ n) {v : Fin n → ℝ} {k : Fin n} {t : ℝ}
    (ht : ∀ i, i ≠ k → circDist (v i * t - v k * t) = (n : ℝ)⁻¹) : Lon n v k (2 * t) := by
  intro i hik
  rw [doubling hn ht i hik]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by norm_num) hn0.le

/-! ## §10  The endpoint reduction is an equivalence (E1075)

Owner's arrangement reduction, as stated in the colleague note of 2026-12-13
("The endpoint cone"): for one subject, divide its distances by the nearest, drop repeated
values, pad to `n − 1` distinct values; every such tuple is realised by an arrangement with the
subject at an end.  So the reading-set form `ExistenceAtN n` and the conjecture
`LonelyRunnerAtN n` are equivalent.  `lonelyRunnerAtN_of_existence` (`DoorsN`) is one direction;
`existenceAtN_of_lr` is the other: a reading set `ds` with `card ≤ n − 1` is padded with the
values `M + 1 + j` (`M` the sum of `ds`), realised as the speeds `1` (the subject) and `1 + a`
for each padded value `a`, all positive, and the subject's lonely instant clears every member of
`ds`.  The padding removes the "excess of the difference-set form over the conjecture" described
in `DoorsN`: a reading set smaller than an arrangement's own is still the reading set of a
subset of a larger one. -/

theorem existenceAtN_of_lr {n : ℕ} (h : LonelyRunnerAtN (n + 1)) : ExistenceAtN (n + 1) := by
  classical
  intro ds hpos hcard
  have hcard' : ds.card ≤ n := by simpa using hcard
  set M : ℝ := ∑ d ∈ ds, d with hMdef
  have hM : ∀ d ∈ ds, d ≤ M := fun d hd =>
    Finset.single_le_sum (fun x hx => (hpos x hx).le) hd
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun x hx => (hpos x hx).le)
  set P : Finset ℝ := (Finset.range (n - ds.card)).image (fun j : ℕ => M + 1 + j) with hPdef
  have hPcard : P.card = n - ds.card := by
    rw [hPdef, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab),
      Finset.card_range]
  have hdisj : Disjoint ds P := by
    rw [Finset.disjoint_left]
    intro d hd hdP
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hdP
    have h1 := hM _ hd
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  set T := ds ∪ P with hTdef
  have hT : T.card = n := by
    rw [hTdef, Finset.card_union_of_disjoint hdisj, hPcard]; omega
  have hTpos : ∀ x ∈ T, 0 < x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h1
    · exact hpos x h1
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
  set e := T.orderEmbOfFin hT with hedef
  have he_mem : ∀ i, e i ∈ T := fun i => T.orderEmbOfFin_mem hT i
  let v : Fin (n + 1) → ℝ := Fin.cons 1 (fun i => 1 + e i)
  have hv : Function.Injective v := by
    refine Fin.cons_injective_iff.mpr ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      have := hTpos _ (he_mem i)
      simp only at hi
      linarith
    · intro a b hab
      exact e.injective (by simpa using hab)
  obtain ⟨t, ht, hl⟩ := h v hv 0
  refine ⟨t, ht, fun d hd => ?_⟩
  have hdT : d ∈ (T : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_union_left _ hd)
  rw [← Finset.range_orderEmbOfFin T hT] at hdT
  obtain ⟨i, hi⟩ := hdT
  have h1 := hl i.succ (Fin.succ_ne_zero i)
  have h2 : v i.succ * t - v 0 * t = d * t := by
    simp only [v, Fin.cons_succ, Fin.cons_zero]
    rw [← hi]; ring
  rw [h2] at h1
  exact h1

/-- **The reading-set form is the conjecture** (`n ≥ 2`). -/
theorem existenceAtN_iff_lr {n : ℕ} (hn : 2 ≤ n) : ExistenceAtN n ↔ LonelyRunnerAtN n := by
  haveI : Fact (2 ≤ n) := ⟨hn⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨lonelyRunnerAtN_of_existence, existenceAtN_of_lr⟩

/-! ## §11  Exact grid plus one add-on: the add-on's wait (E1077)

The owner's example (chat 2026-12-14): `1, 1.1, 3, 4, 5, 6`, subject `1`.  Every runner but one
(the add-on `j`) sits on the grid `A + h·a`, with no grid runner in the subject's slot mod `n`.
At `t = (n m + 1)/(n h)` every grid runner is clear (its phase is `(a i − a k)/n` plus an
integer).  The add-on's reading is `r h`; its phase is `r m + r/n`, which steps by
`ρ = circDist r` per grid lap.  The subject's band has length `2/n` and the clear arc `1 − 2/n`;
if `ρ ≥ 2/n` two consecutive phases cannot both lie in the band, and if `ρ < 2/n` the phase
cannot step over the clear arc, so it leaves the band within `⌈2/(n ρ)⌉` laps.  At order six
the bound is `max 1 ⌈1/(3ρ)⌉` (`grid/grid_addon_wait_v1.py`, 33,055 exact cases).  `ρ = 0`
(the add-on on the grid) is `grid_addon_on_grid`. -/

theorem circDist_add_int_ag (x : ℝ) (z : ℤ) : circDist (x + z) = circDist x := by
  unfold circDist; rw [Int.fract_add_intCast]

theorem circDist_neg_ag (x : ℝ) : circDist (-x) = circDist x := by
  unfold circDist
  by_cases hx : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr hx, hx]
  · rw [Int.fract_neg hx]; rw [min_comm]; ring_nf

/-- A value `x − z ∈ [1/n, 1 − 1/n]` (`z` an integer) is clear. -/
theorem clear_of_mem {n : ℕ} (hn : 0 < n) {x : ℝ} (z : ℤ) (h1 : (n : ℝ)⁻¹ ≤ x - z)
    (h2 : x - z ≤ 1 - (n : ℝ)⁻¹) : (n : ℝ)⁻¹ ≤ circDist x := by
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have he : circDist x = circDist (x - z) := by
    rw [show x - z = x + ((-z : ℤ) : ℝ) by push_cast; ring, circDist_add_int_ag]
  rw [he]
  unfold circDist
  have hf : Int.fract (x - z) = x - z := by
    rw [Int.fract_eq_iff]; exact ⟨by linarith, by linarith, 0, by simp⟩
  rw [hf]
  exact le_min h1 (by linarith)

/-- **Orbit lemma.**  A phase stepping by `ρ ∈ (0, 1/2]` leaves the band `(−1/n, 1/n)`
within `max 1 ⌈2/(n ρ)⌉` steps (`n ≥ 4`). -/
theorem orbit_clear {n : ℕ} (hn : 4 ≤ n) (c ρ : ℝ) (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) :
    ∃ m : ℕ, m ≤ max 1 ⌈2 / (n * ρ)⌉₊ ∧ (n : ℝ)⁻¹ ≤ circDist (c + ρ * m) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by omega
  have hinv : (n : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn4
  have hinv0 : 0 < (n : ℝ)⁻¹ := by positivity
  have h2n : 2 / ((n : ℝ) * ρ) = 2 * (n : ℝ)⁻¹ / ρ := by field_simp
  set f := Int.fract c with hf
  have hf0 := Int.fract_nonneg c
  have hf1 := Int.fract_lt_one c
  have hce : c = (⌊c⌋ : ℝ) + f := by rw [hf, Int.floor_add_fract]
  -- a ceiling step: `m = ⌈g/ρ⌉₊` reaches `g` and overshoots by less than `ρ`
  have hceil : ∀ g : ℝ, 0 ≤ g → g ≤ 2 * (n : ℝ)⁻¹ →
      g ≤ ρ * (⌈g / ρ⌉₊ : ℝ) ∧ ρ * (⌈g / ρ⌉₊ : ℝ) < g + ρ ∧
      ⌈g / ρ⌉₊ ≤ max 1 ⌈2 / (n * ρ)⌉₊ := by
    intro g hg0 hg2
    have hq0 : 0 ≤ g / ρ := div_nonneg hg0 hρ.le
    refine ⟨?_, ?_, ?_⟩
    · have := Nat.le_ceil (g / ρ)
      calc g = ρ * (g / ρ) := by field_simp
        _ ≤ ρ * (⌈g / ρ⌉₊ : ℝ) := by gcongr
    · have := Nat.ceil_lt_add_one hq0
      calc ρ * (⌈g / ρ⌉₊ : ℝ) < ρ * (g / ρ + 1) := by gcongr
        _ = g + ρ := by field_simp
    · refine le_max_of_le_right (Nat.ceil_mono ?_)
      rw [h2n]; gcongr
  rcases lt_or_ge f (n : ℝ)⁻¹ with hlow | hlow
  · -- `f` in the lower half of the band
    rcases le_or_gt (2 * (n : ℝ)⁻¹) ρ with hbig | hsmall
    · refine ⟨1, le_max_left _ _, ?_⟩
      apply clear_of_mem hnN ⌊c⌋ <;> push_cast <;> linarith
    · obtain ⟨h1, h2, hb⟩ := hceil ((n : ℝ)⁻¹ - f) (by linarith) (by linarith)
      refine ⟨_, hb, ?_⟩
      apply clear_of_mem hnN ⌊c⌋ <;> linarith
  · rcases le_or_gt f (1 - (n : ℝ)⁻¹) with hmid | hhigh
    · refine ⟨0, Nat.zero_le _, ?_⟩
      apply clear_of_mem hnN ⌊c⌋ <;> push_cast <;> linarith
    · -- `f` in the upper half of the band
      rcases le_or_gt (2 * (n : ℝ)⁻¹) ρ with hbig | hsmall
      · refine ⟨1, le_max_left _ _, ?_⟩
        apply clear_of_mem hnN (⌊c⌋ + 1) <;> push_cast <;> linarith
      · obtain ⟨h1, h2, hb⟩ := hceil (1 + (n : ℝ)⁻¹ - f) (by linarith) (by linarith)
        refine ⟨_, hb, ?_⟩
        apply clear_of_mem hnN (⌊c⌋ + 1) <;> push_cast <;> linarith

/-- The add-on's phase `r m + c` steps by `circDist r` per lap, in one direction or the other. -/
theorem step_clear {n : ℕ} (hn : 4 ≤ n) (c r : ℝ) (hr : 0 < circDist r) :
    ∃ m : ℕ, m ≤ max 1 ⌈2 / (n * circDist r)⌉₊ ∧ (n : ℝ)⁻¹ ≤ circDist (r * m + c) := by
  have hf0 := Int.fract_nonneg r
  have hf1 := Int.fract_lt_one r
  have hre : r = (⌊r⌋ : ℝ) + Int.fract r := by rw [Int.floor_add_fract]
  have hhalf : circDist r ≤ 1 / 2 := by
    unfold circDist
    rcases le_total (Int.fract r) (1 - Int.fract r) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  rcases le_total (Int.fract r) (1 - Int.fract r) with hle | hle
  · have hρ : circDist r = Int.fract r := by unfold circDist; rw [min_eq_left hle]
    obtain ⟨m, hm, hcl⟩ := orbit_clear hn c (circDist r) hr hhalf
    refine ⟨m, hm, ?_⟩
    have : r * m + c = (c + circDist r * m) + ((⌊r⌋ * m : ℤ) : ℝ) := by
      rw [hρ]; push_cast; nth_rewrite 1 [hre]; ring
    rw [this, circDist_add_int_ag]; exact hcl
  · have hρ : circDist r = 1 - Int.fract r := by unfold circDist; rw [min_eq_right hle]
    obtain ⟨m, hm, hcl⟩ := orbit_clear hn (-c) (circDist r) hr hhalf
    refine ⟨m, hm, ?_⟩
    have : r * m + c = -(-c + circDist r * m) + (((⌊r⌋ + 1) * m : ℤ) : ℝ) := by
      rw [hρ]; push_cast; nth_rewrite 1 [hre]; ring
    rw [this, circDist_add_int_ag, circDist_neg_ag]; exact hcl

/-- **Exact grid plus one add-on.**  Every runner but `j` on the grid `A + h·a`, none in the
subject's slot mod `n`; the add-on's reading `r h` off the grid (`circDist r > 0`).  Then the
subject is lonely at `(n m + 1)/(n h)` for some `m ≤ max 1 ⌈2/(n · circDist r)⌉`. -/
theorem grid_addon_lon {n : ℕ} (hn : 4 ≤ n) (A : ℝ) {h : ℝ} (hh : h ≠ 0) (a : Fin n → ℤ)
    {k j : Fin n} (hjk : j ≠ k) (v : Fin n → ℝ) (hv : ∀ i, i ≠ j → v i = A + h * a i)
    (hocc : ∀ i, i ≠ k → i ≠ j → ¬ (n : ℤ) ∣ a i - a k) {r : ℝ} (hr : v j - v k = r * h)
    (hρ : 0 < circDist r) :
    ∃ m : ℕ, m ≤ max 1 ⌈2 / (n * circDist r)⌉₊ ∧ Lon n v k ((n * m + 1) / (n * h)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨m, hm, hcl⟩ := step_clear hn (r / n) r hρ
  refine ⟨m, hm, ?_⟩
  intro i hik
  by_cases hij : i = j
  · subst hij
    have : v i * ((n * m + 1) / (n * h)) - v k * ((n * m + 1) / (n * h)) = r * m + r / n := by
      rw [← sub_mul, hr]; field_simp
    rw [this]; exact hcl
  · have hvi := hv i hij
    have hvk := hv k (Ne.symm hjk)
    have : v i * ((n * m + 1) / (n * h)) - v k * ((n * m + 1) / (n * h)) =
        (((a i - a k : ℤ) : ℝ) / n) + (((a i - a k) * m : ℤ) : ℝ) := by
      rw [hvi, hvk]; push_cast; field_simp; ring
    rw [this, circDist_add_int_ag]
    exact clear_of_int_not_dvd (by omega) _ (hocc i hik hij)

/-- The add-on on the grid (`r` an integer not divisible by `n`): lonely at `1/(n h)`. -/
theorem grid_addon_on_grid {n : ℕ} (hn : 2 ≤ n) (A : ℝ) {h : ℝ} (hh : h ≠ 0) (a : Fin n → ℤ)
    {k j : Fin n} (hjk : j ≠ k) (v : Fin n → ℝ) (hv : ∀ i, i ≠ j → v i = A + h * a i)
    (hocc : ∀ i, i ≠ k → i ≠ j → ¬ (n : ℤ) ∣ a i - a k) {z : ℤ} (hr : v j - v k = z * h)
    (hz : ¬ (n : ℤ) ∣ z) : Lon n v k (1 / (n * h)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  intro i hik
  by_cases hij : i = j
  · subst hij
    rw [← sub_mul, hr, show (z : ℝ) * h * (1 / (n * h)) = (z : ℝ) / n by field_simp]
    exact clear_of_int_not_dvd hn z hz
  · rw [hv i hij, hv k (Ne.symm hjk),
      show (A + h * a i) * (1 / (n * h)) - (A + h * a k) * (1 / (n * h)) =
        ((a i - a k : ℤ) : ℝ) / n by push_cast; field_simp; ring]
    exact clear_of_int_not_dvd hn _ (hocc i hik hij)

/-! ## §12  A moved grid plus one add-on: the drift budget (E1078)

Owner (chat 2026-12-14): an arrangement not on a grid takes a little more time.  Here every
runner but the subject `k` and the add-on `j` reads `h q_i + δ_i` from the subject, with `q_i`
nonzero mod `p` (a grid of order `p`, any real step `h > 0`, moved by `δ_i`).  At
`t = (p m + 1)/(p h)` a grid reading has phase `q_i/p + δ_i t` plus an integer, at distance at
least `1/p − |δ_i| t` from the integers; the add-on leaves the band within
`M = max 1 ⌈2/(n ρ)⌉` laps (`step_clear`).  So if the drift times the latest instant needed,
`D · (p M + 1)/(p h)`, fits in the slack `1/p − 1/n`, the subject is lonely within `M` laps.
At `p = n` the slack is `0` and only `D = 0` qualifies (the exact case, §11); at `p = n − 1`
the slack is `1/(n (n − 1))`. -/

/-- `circDist` moves by at most the move (from `circDist_lipschitz`). -/
theorem circDist_sub_abs_le (x e : ℝ) : circDist x - |e| ≤ circDist (x + e) := by
  have h := circDist_lipschitz.dist_le_mul (x + e) x
  rw [Real.dist_eq, Real.dist_eq, show x + e - x = e by ring] at h
  simp only [NNReal.coe_one, one_mul] at h
  linarith [(abs_le.mp h).1]

/-- **Moved grid plus one add-on.** -/
theorem moved_grid_addon_lon {n p : ℕ} (hn : 4 ≤ n) (hp : 2 ≤ p) {h : ℝ} (hh : 0 < h)
    (v : Fin n → ℝ) {k j : Fin n} (hjk : j ≠ k) (q : Fin n → ℤ) (δ : Fin n → ℝ)
    (hv : ∀ i, i ≠ k → i ≠ j → v i - v k = h * q i + δ i)
    (hq : ∀ i, i ≠ k → i ≠ j → ¬ (p : ℤ) ∣ q i)
    {r : ℝ} (hr : v j - v k = r * h) (hρ : 0 < circDist r)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ i, i ≠ k → i ≠ j → |δ i| ≤ D)
    (hbudget : D * ((p * (max 1 ⌈2 / (n * circDist r)⌉₊ : ℕ) + 1) / (p * h)) ≤
      (p : ℝ)⁻¹ - (n : ℝ)⁻¹) :
    ∃ m : ℕ, m ≤ max 1 ⌈2 / (n * circDist r)⌉₊ ∧ Lon n v k ((p * m + 1) / (p * h)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  obtain ⟨m, hm, hcl⟩ := step_clear hn (r / p) r hρ
  refine ⟨m, hm, ?_⟩
  set M := max 1 ⌈2 / (n * circDist r)⌉₊
  have ht0 : 0 ≤ ((p : ℝ) * m + 1) / (p * h) := by positivity
  have htM : ((p : ℝ) * m + 1) / (p * h) ≤ ((p : ℝ) * (M : ℕ) + 1) / (p * h) := by
    have : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
    gcongr
  intro i hik
  have hsub : ∀ x y t : ℝ, x * t - y * t = (x - y) * t := fun x y t => by ring
  rw [hsub]
  by_cases hij : i = j
  · subst hij
    rw [hr, show r * h * (((p : ℝ) * m + 1) / (p * h)) = r * m + r / p by field_simp]
    exact hcl
  · rw [hv i hik hij]
    set t := ((p : ℝ) * m + 1) / (p * h) with htdef
    have hphase : (h * q i + δ i) * t = ((q i : ℝ) / p + δ i * t) + ((q i * m : ℤ) : ℝ) := by
      rw [htdef]; push_cast; field_simp; ring
    rw [hphase, circDist_add_int_ag]
    have hgrid : (p : ℝ)⁻¹ ≤ circDist ((q i : ℝ) / p) := clear_of_int_not_dvd hp _ (hq i hik hij)
    have hmove := circDist_sub_abs_le ((q i : ℝ) / p) (δ i * t)
    have hdt : |δ i * t| ≤ D * (((p : ℝ) * (M : ℕ) + 1) / (p * h)) := by
      rw [abs_mul, abs_of_nonneg ht0]
      calc |δ i| * t ≤ D * t := by gcongr; exact hD i hik hij
        _ ≤ _ := by gcongr
    linarith

/-! ## §13  Several add-ons at separated scales (E1079)

Owner (chat 2026-12-14): several add-ons.  With `n − 2` add-ons the grid is one runner and the
statement is the conjecture itself, and two add-ons at the same scale can block every grid
instant (readings `1/2` and `7/2` over a step-`1` grid alternate in the band).  What holds is a
nested form.  An add-on with step `ρ` per grid lap is clear on a RUN of `L` consecutive laps
whenever `L ρ ≤ 1 − 2/n`, entered within `⌈1/ρ⌉` laps of any start (`step_run`).  If each add-on's
run is long enough to hold the next add-on's wait and run, `⌈1/ρ_{j+1}⌉ + L_{j+1} ≤ L_j`, all
add-ons are clear together within `Σ ⌈1/ρ_j⌉` laps (`nested_runs`).  With a moved grid of order
`p` and drift budget for that many laps, the subject is lonely (`moved_grid_addons_lon`). -/

/-- **Run lemma.**  A phase stepping up by `ρ > 0` is clear on `L` consecutive steps
(`L ρ ≤ 1 − 2/n`), entered within `⌈1/ρ⌉` steps of any start `m0`. -/
theorem run_clear {n : ℕ} (hn : 0 < n) (c ρ : ℝ) (hρ : 0 < ρ) (L : ℕ)
    (hL : (L : ℝ) * ρ ≤ 1 - 2 / n) (m0 : ℕ) :
    ∃ e : ℕ, m0 ≤ e ∧ e ≤ m0 + ⌈1 / ρ⌉₊ ∧
      ∀ i : ℕ, i < L → (n : ℝ)⁻¹ ≤ circDist (c + ρ * ((e : ℝ) + i)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2n : (2 : ℝ) / n = 2 * (n : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  set x := c + ρ * m0 with hx
  set N : ℤ := ⌈x - (n : ℝ)⁻¹⌉ with hN
  set g : ℝ := N + (n : ℝ)⁻¹ - x with hg
  have hg0 : 0 ≤ g := by have := Int.le_ceil (x - (n : ℝ)⁻¹); rw [hg]; linarith
  have hg1 : g < 1 := by have := Int.ceil_lt_add_one (x - (n : ℝ)⁻¹); rw [hg]; linarith
  have hq0 : 0 ≤ g / ρ := div_nonneg hg0 hρ.le
  set k := ⌈g / ρ⌉₊ with hk
  have hk1 : g ≤ ρ * (k : ℝ) := by
    have := Nat.le_ceil (g / ρ)
    calc g = ρ * (g / ρ) := by field_simp
      _ ≤ ρ * (k : ℝ) := by gcongr
  have hk2 : ρ * (k : ℝ) < g + ρ := by
    have := Nat.ceil_lt_add_one hq0
    calc ρ * (k : ℝ) < ρ * (g / ρ + 1) := by gcongr
      _ = g + ρ := by field_simp
  have hkb : k ≤ ⌈1 / ρ⌉₊ := Nat.ceil_mono (by gcongr)
  refine ⟨m0 + k, by omega, by omega, ?_⟩
  intro i hi
  have hiL : (i : ℝ) + 1 ≤ L := by exact_mod_cast hi
  have hρi : ρ * ((i : ℝ) + 1) ≤ 1 - 2 / n := by nlinarith
  apply clear_of_mem hn N
  · push_cast; nlinarith
  · push_cast; rw [h2n] at hρi; nlinarith

/-- The run lemma for a reading `r` per lap (either direction of `r` mod 1). -/
theorem step_run {n : ℕ} (hn : 0 < n) (c r : ℝ) (hr : 0 < circDist r) (L : ℕ)
    (hL : (L : ℝ) * circDist r ≤ 1 - 2 / n) (m0 : ℕ) :
    ∃ e : ℕ, m0 ≤ e ∧ e ≤ m0 + ⌈1 / circDist r⌉₊ ∧
      ∀ i : ℕ, i < L → (n : ℝ)⁻¹ ≤ circDist (r * ((e : ℝ) + i) + c) := by
  have hre : r = (⌊r⌋ : ℝ) + Int.fract r := by rw [Int.floor_add_fract]
  rcases le_total (Int.fract r) (1 - Int.fract r) with hle | hle
  · have hρ : circDist r = Int.fract r := by unfold circDist; rw [min_eq_left hle]
    obtain ⟨e, h1, h2, hcl⟩ := run_clear hn c (circDist r) hr L hL m0
    refine ⟨e, h1, h2, fun i hi => ?_⟩
    have : r * ((e : ℝ) + i) + c =
        (c + circDist r * ((e : ℝ) + i)) + ((⌊r⌋ * (e + i : ℕ) : ℤ) : ℝ) := by
      rw [hρ]; push_cast; nth_rewrite 1 [hre]; ring
    rw [this, circDist_add_int_ag]; exact hcl i hi
  · have hρ : circDist r = 1 - Int.fract r := by unfold circDist; rw [min_eq_right hle]
    obtain ⟨e, h1, h2, hcl⟩ := run_clear hn (-c) (circDist r) hr L hL m0
    refine ⟨e, h1, h2, fun i hi => ?_⟩
    have : r * ((e : ℝ) + i) + c =
        -(-c + circDist r * ((e : ℝ) + i)) + (((⌊r⌋ + 1) * (e + i : ℕ) : ℤ) : ℝ) := by
      rw [hρ]; push_cast; nth_rewrite 1 [hre]; ring
    rw [this, circDist_add_int_ag, circDist_neg_ag]; exact hcl i hi

/-- **Nested runs.**  Add-ons `0, …, K − 1` with steps `r j` (`circDist (r j) > 0`) and run
lengths `L j ≥ 1`, `L j · circDist (r j) ≤ 1 − 2/n`, nested: `⌈1/ρ_{j+1}⌉ + L (j+1) ≤ L j`.
Then for each `j < K` there is a run of `L j` laps, starting within `Σ_{i ≤ j} ⌈1/ρ_i⌉`, on
which add-ons `0, …, j` are all clear. -/
theorem nested_runs {n : ℕ} (hn : 0 < n) (K : ℕ) (r c : ℕ → ℝ) (L : ℕ → ℕ)
    (hr : ∀ j, j < K → 0 < circDist (r j))
    (hL : ∀ j, j < K → (L j : ℝ) * circDist (r j) ≤ 1 - 2 / n)
    (hnest : ∀ j, j + 1 < K → ⌈1 / circDist (r (j + 1))⌉₊ + L (j + 1) ≤ L j) :
    ∀ j, j < K → ∃ e : ℕ, e ≤ ∑ i ∈ Finset.range (j + 1), ⌈1 / circDist (r i)⌉₊ ∧
      ∀ i : ℕ, i < L j → ∀ a, a ≤ j → (n : ℝ)⁻¹ ≤ circDist (r a * ((e : ℝ) + i) + c a) := by
  intro j
  induction j with
  | zero =>
    intro h0
    obtain ⟨e, -, h2, hcl⟩ := step_run hn (c 0) (r 0) (hr 0 h0) (L 0) (hL 0 h0) 0
    refine ⟨e, by simpa using h2, fun i hi a ha => ?_⟩
    have : a = 0 := by omega
    subst this; exact hcl i hi
  | succ j ih =>
    intro hj
    obtain ⟨e0, he0, hcl0⟩ := ih (by omega)
    obtain ⟨e, h1, h2, hcl⟩ :=
      step_run hn (c (j + 1)) (r (j + 1)) (hr _ hj) (L (j + 1)) (hL _ hj) e0
    have hn' := hnest j hj
    refine ⟨e, ?_, fun i hi a ha => ?_⟩
    · rw [Finset.sum_range_succ]; omega
    · rcases Nat.lt_or_ge a (j + 1) with hlt | hge
      · have hidx : e - e0 + i < L j := by omega
        have := hcl0 (e - e0 + i) hidx a (by omega)
        have hcast : ((e0 : ℝ) + ((e - e0 + i : ℕ) : ℝ)) = (e : ℝ) + i := by
          have : e0 + (e - e0 + i) = e + i := by omega
          exact_mod_cast this
        rwa [hcast] at this
      · have : a = j + 1 := by omega
        subst this; exact hcl i hi

/-- **A moved grid plus several add-ons at separated scales.**  Runners other than the subject
`k` and the add-ons `idx j` (`j < K`, `K ≥ 1`) read `h q_i + δ_i`, `q_i` nonzero mod `p`,
`|δ_i| ≤ D`; add-on `j` reads `r j · h` with nested runs as in `nested_runs`.  If the drift
budget holds for `Mtot = Σ ⌈1/ρ_j⌉` laps, the subject is lonely at `(p m + 1)/(p h)` for some
`m ≤ Mtot`.  `D = 0`, `p = n` is the exact grid. -/
theorem moved_grid_addons_lon {n p : ℕ} (hn : 4 ≤ n) (hp : 2 ≤ p) {h : ℝ} (hh : 0 < h)
    (v : Fin n → ℝ) (k : Fin n) (K : ℕ) (hK : 0 < K) (idx : ℕ → Fin n)
    (q : Fin n → ℤ) (δ : Fin n → ℝ)
    (hv : ∀ i, i ≠ k → (∀ j, j < K → i ≠ idx j) → v i - v k = h * q i + δ i)
    (hq : ∀ i, i ≠ k → (∀ j, j < K → i ≠ idx j) → ¬ (p : ℤ) ∣ q i)
    (r : ℕ → ℝ) (hadd : ∀ j, j < K → v (idx j) - v k = r j * h)
    (L : ℕ → ℕ) (hr : ∀ j, j < K → 0 < circDist (r j))
    (hL : ∀ j, j < K → (L j : ℝ) * circDist (r j) ≤ 1 - 2 / n)
    (hL1 : ∀ j, j < K → 1 ≤ L j)
    (hnest : ∀ j, j + 1 < K → ⌈1 / circDist (r (j + 1))⌉₊ + L (j + 1) ≤ L j)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ i, i ≠ k → (∀ j, j < K → i ≠ idx j) → |δ i| ≤ D)
    (hbudget : D * ((p * (∑ i ∈ Finset.range K, ⌈1 / circDist (r i)⌉₊ : ℕ) + 1) / (p * h)) ≤
      (p : ℝ)⁻¹ - (n : ℝ)⁻¹) :
    ∃ m : ℕ, m ≤ ∑ i ∈ Finset.range K, ⌈1 / circDist (r i)⌉₊ ∧
      Lon n v k ((p * m + 1) / (p * h)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  obtain ⟨m, hm, hcl⟩ := nested_runs (show 0 < n by omega) K r (fun j => r j / p) L hr hL hnest
    (K - 1) (by omega)
  have hKs : K - 1 + 1 = K := by omega
  rw [hKs] at hm
  refine ⟨m, hm, ?_⟩
  set Mt := ∑ i ∈ Finset.range K, ⌈1 / circDist (r i)⌉₊
  have ht0 : 0 ≤ ((p : ℝ) * m + 1) / (p * h) := by positivity
  have htM : ((p : ℝ) * m + 1) / (p * h) ≤ ((p : ℝ) * (Mt : ℕ) + 1) / (p * h) := by
    have : (m : ℝ) ≤ (Mt : ℝ) := by exact_mod_cast hm
    gcongr
  intro i hik
  have hsub : ∀ x y t : ℝ, x * t - y * t = (x - y) * t := fun x y t => by ring
  rw [hsub]
  by_cases hia : ∃ j, j < K ∧ i = idx j
  · obtain ⟨j, hj, rfl⟩ := hia
    rw [hadd j hj, show r j * h * (((p : ℝ) * m + 1) / (p * h)) =
        r j * ((m : ℝ) + (0 : ℕ)) + r j / p by push_cast; field_simp; ring]
    exact hcl 0 (by have := hL1 (K - 1) (by omega); omega) j (by omega)
  · simp only [not_exists, not_and] at hia
    have hne : ∀ j, j < K → i ≠ idx j := fun j hj => hia j hj
    rw [hv i hik hne]
    set t := ((p : ℝ) * m + 1) / (p * h) with htdef
    have hphase : (h * q i + δ i) * t = ((q i : ℝ) / p + δ i * t) + ((q i * m : ℤ) : ℝ) := by
      rw [htdef]; push_cast; field_simp; ring
    rw [hphase, circDist_add_int_ag]
    have hgrid : (p : ℝ)⁻¹ ≤ circDist ((q i : ℝ) / p) := clear_of_int_not_dvd hp _ (hq i hik hne)
    have hmove := circDist_sub_abs_le ((q i : ℝ) / p) (δ i * t)
    have hdt : |δ i * t| ≤ D * (((p : ℝ) * (Mt : ℕ) + 1) / (p * h)) := by
      rw [abs_mul, abs_of_nonneg ht0]
      calc |δ i| * t ≤ D * t := by gcongr; exact hD i hik hne
        _ ≤ _ := by gcongr
    linarith

end LRC.SpecN.ArrangementGrid
