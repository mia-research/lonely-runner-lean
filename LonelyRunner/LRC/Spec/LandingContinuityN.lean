import LonelyRunner.LRC.Spec.DyadicCapN

/-!
# The landing moves continuously where it should (order eight)

2026-12-12.  Lean form of `docs/n8/lower/DYADIC_ORDER8_NBHD_v2.md` §7, first item and the "if" half
of the second item.

**Objects reused (by exact name, unchanged).**  `Arrangement.LonelyAt`, `Arrangement.sep`,
`Arrangement.sep_eq`, `Arrangement.circDist_abs_mul` (`LRC/Cascade/Arrangement.lean`); `circDist`,
`circDist_continuous`, `circDist_eq_infDist` (`LRC/Defs.lean`); `LRC.SpecN.DyadicCap.LandsBy`,
`LRC.SpecN.DyadicCap.landsBy_of_lonelyAt` (`LRC/Spec/DyadicCapN.lean`).

**New objects.**

* `IsFirstLonely v k x` — `x > 0`, subject `k` lonely at `x`, and `x ≤` every positive lonely
  instant (the first lonely instant; at most one, `isFirstLonely_unique`).
* `landsBy_isFirstLonely` — the fixed point that `LandsBy v k θ` names is an `IsFirstLonely` instant
  and is a fixed point of the move, so "the landing of the cascade" and "the first lonely instant"
  are the same number whenever `LandsBy` holds.
* `not_lonely_nbhd` — **no early isolation appears under perturbation** (lower semicontinuity of
  the landing): if subject `k` of `v` is not lonely at any `t ∈ (0, T]`, the same holds for every
  `v'` in a neighbourhood of `v`.  No hypothesis on `v` at all (the brief's `v i ≠ v k` is not
  needed: near `t = 0` *every* reading is blocked, uniformly in `v'`).
* `landing_mem_of_strict` — general form of continuity: no lonely instant of `v` on `(0, a]`, every
  reading strictly clear at some `t₀ > 0`; then every injective `v'` near `v` has `LandsBy v' k t₀`
  and its landing (the cascade's fixed point, an `IsFirstLonely` instant) lies in `(a, t₀]`.
* `landing_continuous` — the brief's item 2: `L` the first lonely instant of `v`, `ε > 0`, some
  `t₀ ∈ (L, L + ε)` with every reading strictly clear: every injective `v'` near `v` lands by `t₀`,
  has a first lonely instant, and every first lonely instant of `v'` lies in `(L − ε, L + ε)`.
* `strict_of_interior` — item 3: if subject `k` is lonely on all of `[L, R]` and `L < t < R`, every
  reading is strictly clear at `t`.
* `landing_continuous_of_width` — items 2 + 3: `L` the first lonely instant of `v`, lonely on
  `[L, R]` with `L < R`: for every `ε > 0` every injective `v'` near `v` has its landing in
  `(L − ε, L + ε)`.

**Scope.**  Any real `v : Fin 8 → ℝ` (injectivity is required only of the perturbed `v'`, where
`landsBy_of_lonelyAt` needs it), one subject `k`, the threshold `1/8`.  Neighbourhoods are in the
product topology on `Fin 8 → ℝ` and are not explicit (no radius is given).

**Not proved here (explicit complement).**  Nothing about *where* the landing of `v` is, or that `v`
has one at all (existence is a hypothesis: `IsFirstLonely v k L`, or the strictly clear `t₀`).
Nothing for an isolated landing (`R = L`, no strictly clear instant just after `L`): the converse
"isolated ⇒ discontinuous" of note §7 is **not** proved, nor is any statement about where a nearby
landing falls in that case.  No radius for the neighbourhoods.  No statement about the cascade's
intermediate iterates beyond what `LandsBy` already carries.

No `sorry`, no `admit`, no `native_decide`, no new axioms.
-/

namespace LRC.SpecN.LandingContinuity

open Filter Topology Set LRC.Spec Arrangement MomentIterationN LRC.SpecN.DyadicCap

/-! ## The first lonely instant -/

/-- **The first lonely instant of subject `k`.** -/
def IsFirstLonely (v : Fin 8 → ℝ) (k : Fin 8) (x : ℝ) : Prop :=
  0 < x ∧ LonelyAt v k x ∧ ∀ s : ℝ, 0 < s → LonelyAt v k s → x ≤ s

/-- There is at most one first lonely instant. -/
theorem isFirstLonely_unique {v : Fin 8 → ℝ} {k : Fin 8} {x y : ℝ}
    (hx : IsFirstLonely v k x) (hy : IsFirstLonely v k y) : x = y :=
  le_antisymm (hx.2.2 y hy.1 hy.2.1) (hy.2.2 x hx.1 hx.2.1)

/-- **The cascade's landing is the first lonely instant.**  The fixed point named by `LandsBy` is a
fixed point of the move and an `IsFirstLonely` instant, at most `θ`. -/
theorem landsBy_isFirstLonely {v : Fin 8 → ℝ} {k : Fin 8} {θ : ℝ} (h : LandsBy v k θ) :
    ∃ N : ℕ, move 8 (diffSet v k) ((move 8 (diffSet v k))^[N] (firstReading v k))
        = (move 8 (diffSet v k))^[N] (firstReading v k) ∧
      IsFirstLonely v k ((move 8 (diffSet v k))^[N] (firstReading v k)) ∧
      (move 8 (diffSet v k))^[N] (firstReading v k) ≤ θ := by
  obtain ⟨-, N, hfix, hpos, hlon, hle, hleast⟩ := h
  exact ⟨N, hfix, ⟨hpos, hlon, hleast⟩, hle⟩

/-! ## Circle distance against an integer -/

/-- `circDist x` is at most the distance from `x` to any integer. -/
theorem circDist_le_abs_sub_int (x : ℝ) (m : ℤ) : circDist x ≤ |x - m| := by
  rw [circDist_eq_infDist, ← Real.dist_eq]
  exact Metric.infDist_le_dist_of_mem ⟨m, rfl⟩

/-- `circDist x ≤ |x|`. -/
theorem circDist_le_abs (x : ℝ) : circDist x ≤ |x| := by
  simpa using circDist_le_abs_sub_int x 0

/-! ## Item 1: no early isolation appears under perturbation -/

/-- Near `t = 0` every reading is blocked: if `|v' i − v' k| < D` and `0 < t ≤ 1 / (8 D)`, then
`i` is in the way of `k` at `t`. -/
theorem blocked_early {v' : Fin 8 → ℝ} {k i : Fin 8} {D t : ℝ} (hD : |v' i - v' k| < D)
    (ht : 0 < t) (htD : t ≤ 1 / (8 * D)) : circDist (sep v' k i t) < (8 : ℝ)⁻¹ := by
  have hDpos : 0 < D := lt_of_le_of_lt (abs_nonneg _) hD
  refine lt_of_le_of_lt (circDist_le_abs _) ?_
  rw [sep_eq, abs_mul, abs_of_pos ht]
  calc |v' i - v' k| * t < D * t := mul_lt_mul_of_pos_right hD ht
    _ ≤ D * (1 / (8 * D)) := mul_le_mul_of_nonneg_left htD hDpos.le
    _ = (8 : ℝ)⁻¹ := by field_simp

/-- **No early isolation appears under perturbation (lower semicontinuity of the landing).**  If
subject `k` of `v` is lonely at no instant of `(0, T]`, then neither is subject `k` of any `v'` in a
neighbourhood of `v`.  No hypothesis on `v`. -/
theorem not_lonely_nbhd {v : Fin 8 → ℝ} {k : Fin 8} {T : ℝ}
    (h : ∀ t ∈ Ioc 0 T, ¬ LonelyAt v k t) :
    ∀ᶠ v' in 𝓝 v, ∀ t ∈ Ioc 0 T, ¬ LonelyAt v' k t := by
  -- a reading other than the subject
  obtain ⟨i, hik⟩ : ∃ i : Fin 8, i ≠ k := ⟨k + 1, by
    intro h; have := congrArg (fun x : Fin 8 => x - k) h; simp at this⟩
  set D : ℝ := |v i - v k| + 1 with hDdef
  have hDpos : 0 < D := by positivity
  set δ : ℝ := 1 / (8 * D) with hδdef
  -- (a) the bound on the reading `i` persists near `v`
  have hA : ∀ᶠ v' in 𝓝 v, |v' i - v' k| < D := by
    have hc : ContinuousAt (fun v' : Fin 8 → ℝ => |v' i - v' k|) v :=
      ((continuous_apply i).sub (continuous_apply k)).abs.continuousAt
    exact hc.eventually_lt continuousAt_const (by rw [hDdef]; linarith)
  -- (b) on the compact `[δ, T]` some reading is strictly in the way, uniformly near `v`
  have hB : ∀ᶠ v' in 𝓝 v, ∀ t ∈ Icc δ T,
      ∃ j : Fin 8, j ≠ k ∧ circDist (sep v' k j t) < (8 : ℝ)⁻¹ := by
    refine (isCompact_Icc (a := δ) (b := T)).eventually_forall_of_forall_eventually ?_
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    have hnl := h t ⟨htpos, ht.2⟩
    unfold LonelyAt at hnl
    push Not at hnl
    obtain ⟨j, hjk, hj⟩ := hnl
    have hc : ContinuousAt (fun z : (Fin 8 → ℝ) × ℝ => circDist (sep z.1 k j z.2)) (v, t) := by
      unfold sep
      exact (circDist_continuous.comp
        ((((continuous_apply j).comp continuous_fst).mul continuous_snd).sub
          (((continuous_apply k).comp continuous_fst).mul continuous_snd))).continuousAt
    filter_upwards [hc.eventually_lt continuousAt_const hj] with z hz
    exact ⟨j, hjk, hz⟩
  filter_upwards [hA, hB] with v' hv'A hv'B
  intro t ht hl
  rcases le_or_gt t δ with htδ | htδ
  · exact absurd (hl i hik) (not_le.mpr (blocked_early hv'A ht.1 htδ))
  · obtain ⟨j, hjk, hj⟩ := hv'B t ⟨htδ.le, ht.2⟩
    exact absurd (hl j hjk) (not_le.mpr hj)

/-! ## Item 2: continuity of the landing given a strictly clear instant -/

/-- **General form.**  No lonely instant of subject `k` of `v` on `(0, a]`; every reading strictly
clear at `t₀ > 0`.  Then every injective `v'` near `v` lands by `t₀`, and its landing (the
cascade's fixed point, an `IsFirstLonely` instant) lies in `(a, t₀]`. -/
theorem landing_mem_of_strict {v : Fin 8 → ℝ} {k : Fin 8} {a t₀ : ℝ}
    (hno : ∀ s ∈ Ioc 0 a, ¬ LonelyAt v k s) (ht₀ : 0 < t₀)
    (hclear : ∀ i : Fin 8, i ≠ k → (8 : ℝ)⁻¹ < circDist (sep v k i t₀)) :
    ∀ᶠ v' in 𝓝 v, Function.Injective v' →
      LandsBy v' k t₀ ∧
      ∃ N : ℕ, move 8 (diffSet v' k) ((move 8 (diffSet v' k))^[N] (firstReading v' k))
          = (move 8 (diffSet v' k))^[N] (firstReading v' k) ∧
        IsFirstLonely v' k ((move 8 (diffSet v' k))^[N] (firstReading v' k)) ∧
        a < (move 8 (diffSet v' k))^[N] (firstReading v' k) ∧
        (move 8 (diffSet v' k))^[N] (firstReading v' k) ≤ t₀ := by
  -- strict clearance at `t₀` persists (`lonely_nbhd_of_strict` through the readings)
  have hlon : ∀ᶠ v' in 𝓝 v, LonelyAt v' k t₀ := by
    rw [show (∀ᶠ v' in 𝓝 v, LonelyAt v' k t₀) ↔
        ∀ᶠ v' in 𝓝 v, ∀ i : Fin 8, i ≠ k → (8 : ℝ)⁻¹ ≤ circDist (sep v' k i t₀) from Iff.rfl]
    have hall : ∀ i : Fin 8, ∀ᶠ v' in 𝓝 v, i ≠ k → (8 : ℝ)⁻¹ ≤ circDist (sep v' k i t₀) := by
      intro i
      by_cases hik : i = k
      · exact Eventually.of_forall (fun _ h => absurd hik h)
      · have hc : ContinuousAt (fun v' : Fin 8 → ℝ => circDist (sep v' k i t₀)) v := by
          unfold sep
          exact (circDist_continuous.comp
            (((continuous_apply i).mul continuous_const).sub
              ((continuous_apply k).mul continuous_const))).continuousAt
        filter_upwards [continuousAt_const.eventually_lt hc (hclear i hik)] with v' hv' _
        exact hv'.le
    exact eventually_all.mpr hall
  filter_upwards [hlon, not_lonely_nbhd hno] with v' hv'l hv'n hinj
  have hland : LandsBy v' k t₀ := landsBy_of_lonelyAt hinj k ht₀ hv'l
  obtain ⟨N, hfix, hfirst, hle⟩ := landsBy_isFirstLonely hland
  refine ⟨hland, N, hfix, hfirst, ?_, hle⟩
  by_contra hlt
  push Not at hlt
  exact hv'n _ ⟨hfirst.1, hlt⟩ hfirst.2.1

/-- **Continuity of the landing (brief item 2).**  `L` the first lonely instant of subject `k` of
`v`, `ε > 0`, and some `t₀ ∈ (L, L + ε)` at which every reading is strictly clear.  Then every
injective `v'` near `v` lands by `t₀`, has a first lonely instant (the cascade's fixed point), and
every first lonely instant of `v'` lies in `(L − ε, L + ε)`. -/
theorem landing_continuous {v : Fin 8 → ℝ} {k : Fin 8} {L ε t₀ : ℝ}
    (hL : IsFirstLonely v k L) (hε : 0 < ε) (ht₀ : t₀ ∈ Ioo L (L + ε))
    (hclear : ∀ i : Fin 8, i ≠ k → (8 : ℝ)⁻¹ < circDist (sep v k i t₀)) :
    ∀ᶠ v' in 𝓝 v, Function.Injective v' →
      LandsBy v' k t₀ ∧ (∃ x : ℝ, IsFirstLonely v' k x) ∧
      ∀ x : ℝ, IsFirstLonely v' k x → x ∈ Ioo (L - ε) (L + ε) := by
  have hno : ∀ s ∈ Ioc 0 (L - ε), ¬ LonelyAt v k s := by
    intro s hs hls
    have := hL.2.2 s hs.1 hls
    linarith [hs.2]
  have ht₀pos : 0 < t₀ := lt_trans hL.1 ht₀.1
  filter_upwards [landing_mem_of_strict hno ht₀pos hclear] with v' hv' hinj
  obtain ⟨hland, N, -, hfirst, hlo, hhi⟩ := hv' hinj
  refine ⟨hland, ⟨_, hfirst⟩, fun x hx => ?_⟩
  rw [isFirstLonely_unique hx hfirst]
  exact ⟨hlo, lt_of_le_of_lt hhi ht₀.2⟩

/-! ## Item 3: interior points of a lonely interval are strictly clear -/

/-- **Interior points of a lonely interval are strictly clear.**  Subject `k` lonely at every
instant of `[L, R]`, `L < t < R`: every reading is strictly clear at `t`.  (A reading at exactly
`1/8` at `t` is in the way on one side of `t`.) -/
theorem strict_of_interior {v : Fin 8 → ℝ} {k : Fin 8} {L R t : ℝ}
    (hlon : ∀ s ∈ Icc L R, LonelyAt v k s) (ht : t ∈ Ioo L R) :
    ∀ i : Fin 8, i ≠ k → (8 : ℝ)⁻¹ < circDist (sep v k i t) := by
  intro i hik
  have hge : (8 : ℝ)⁻¹ ≤ circDist (sep v k i t) := hlon t ⟨ht.1.le, ht.2.le⟩ i hik
  refine lt_of_le_of_ne hge ?_
  intro heq
  set d : ℝ := |v i - v k| with hd
  -- readings through `|d|`
  have hread : ∀ s : ℝ, circDist (sep v k i s) = circDist (d * s) := by
    intro s; rw [sep_eq, hd, circDist_abs_mul]
  rw [hread] at heq
  -- `d ≠ 0`: otherwise the reading is `0`
  have hd0 : 0 < d := by
    rcases (abs_nonneg (v i - v k)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : circDist (d * t) = 0 := by
        rw [hd, ← h, zero_mul]; simp [circDist]
      rw [this] at heq; norm_num at heq
  set x : ℝ := d * t with hx
  set η : ℝ := min ((t - L) / 2) (min ((R - t) / 2) (1 / (16 * d))) with hη
  have hη0 : 0 < η := by
    have h1 : 0 < (t - L) / 2 := by linarith [ht.1]
    have h2 : 0 < (R - t) / 2 := by linarith [ht.2]
    have h3 : 0 < 1 / (16 * d) := by positivity
    exact lt_min h1 (lt_min h2 h3)
  have hηL : η ≤ (t - L) / 2 := min_le_left _ _
  have hηR : η ≤ (R - t) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hηd : η ≤ 1 / (16 * d) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hdη0 : 0 < d * η := mul_pos hd0 hη0
  have hdη : d * η ≤ 1 / 16 := by
    calc d * η ≤ d * (1 / (16 * d)) := mul_le_mul_of_nonneg_left hηd hd0.le
      _ = 1 / 16 := by field_simp
  have hfl : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hcases : Int.fract x = (8 : ℝ)⁻¹ ∨ 1 - Int.fract x = (8 : ℝ)⁻¹ := by
    unfold circDist at heq
    rcases min_choice (Int.fract x) (1 - Int.fract x) with h | h
    · left; rw [← h]; exact heq.symm
    · right; rw [← h]; exact heq.symm
  rcases hcases with hf | hf
  · -- fract = 1/8: in the way just before `t`
    have hs : t - η ∈ Icc L R := ⟨by linarith, by linarith [ht.2]⟩
    have hge' := hlon (t - η) hs i hik
    rw [hread] at hge'
    have hle := circDist_le_abs_sub_int (d * (t - η)) ⌊x⌋
    have hval : d * (t - η) - (⌊x⌋ : ℝ) = (8 : ℝ)⁻¹ - d * η := by
      have : d * (t - η) = x - d * η := by rw [hx]; ring
      rw [this]; linarith
    rw [hval, abs_of_pos (by norm_num; linarith)] at hle
    linarith
  · -- fract = 7/8: in the way just after `t`
    have hs : t + η ∈ Icc L R := ⟨by linarith [ht.1], by linarith⟩
    have hge' := hlon (t + η) hs i hik
    rw [hread] at hge'
    have hle := circDist_le_abs_sub_int (d * (t + η)) (⌊x⌋ + 1)
    have hval : d * (t + η) - ((⌊x⌋ + 1 : ℤ) : ℝ) = -((8 : ℝ)⁻¹ - d * η) := by
      have : d * (t + η) = x + d * η := by rw [hx]; ring
      rw [this]; push_cast; linarith
    rw [hval, abs_neg, abs_of_pos (by norm_num; linarith)] at hle
    linarith

/-- **Landing in a component of positive width ⇒ continuity (items 2 + 3).**  `L` the first lonely
instant of subject `k` of `v`, subject `k` lonely on all of `[L, R]` with `L < R`.  For every
`ε > 0`, every injective `v'` near `v` lands by some `t₀ < L + ε` and every first lonely instant of
`v'` lies in `(L − ε, L + ε)`. -/
theorem landing_continuous_of_width {v : Fin 8 → ℝ} {k : Fin 8} {L R ε : ℝ}
    (hL : IsFirstLonely v k L) (hLR : L < R) (hlon : ∀ s ∈ Icc L R, LonelyAt v k s)
    (hε : 0 < ε) :
    ∀ᶠ v' in 𝓝 v, Function.Injective v' →
      LandsBy v' k (L + min ε (R - L) / 2) ∧ (∃ x : ℝ, IsFirstLonely v' k x) ∧
      ∀ x : ℝ, IsFirstLonely v' k x → x ∈ Ioo (L - ε) (L + ε) := by
  have hm : 0 < min ε (R - L) := lt_min hε (by linarith)
  have hm1 : min ε (R - L) ≤ ε := min_le_left _ _
  have hm2 : min ε (R - L) ≤ R - L := min_le_right _ _
  have ht₀ : L + min ε (R - L) / 2 ∈ Ioo L (L + ε) := ⟨by linarith, by linarith⟩
  have ht₀' : L + min ε (R - L) / 2 ∈ Ioo L R := ⟨by linarith, by linarith⟩
  exact landing_continuous hL hε ht₀ (strict_of_interior hlon ht₀')

end LRC.SpecN.LandingContinuity

#print axioms LRC.SpecN.LandingContinuity.isFirstLonely_unique
#print axioms LRC.SpecN.LandingContinuity.landsBy_isFirstLonely
#print axioms LRC.SpecN.LandingContinuity.circDist_le_abs_sub_int
#print axioms LRC.SpecN.LandingContinuity.circDist_le_abs
#print axioms LRC.SpecN.LandingContinuity.blocked_early
#print axioms LRC.SpecN.LandingContinuity.not_lonely_nbhd
#print axioms LRC.SpecN.LandingContinuity.landing_mem_of_strict
#print axioms LRC.SpecN.LandingContinuity.landing_continuous
#print axioms LRC.SpecN.LandingContinuity.strict_of_interior
#print axioms LRC.SpecN.LandingContinuity.landing_continuous_of_width
