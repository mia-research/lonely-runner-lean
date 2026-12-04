import ZCodeTailKOneActiveDec4CoreV2
import ZCodeTailKOneActiveBeyondW1Dec4V1
import TailThirdHandoverV2

set_option maxHeartbeats 800000

/-! Exact continuation of the actual A1/A2/A3 anchor-return branch after
`AnchorReturnAt ds Q` (`7/8 < Q < 9/8`, `InWay 1 Q`, `IsMove ds Q (9/8)`),
starting from the exact producer leaf data (`Q < 2357/2508`, base ratios
`19 < b`, `19/3 < c`, `3c < b`, `7f < 3c`, `7x < 3c`, `3x < b`, and own-opening
integer labels).

No bespoke mechanism type is introduced:
1. Reader `1` is the normalized `d_min`-scaled slowest disparity (NOT a
   stationary physical runner). Its own opening at `9/8 = 1 + 1/8` is the
   same native own-opening mechanism at shifted integer label `k = 1`, with
   clear window `[9/8, 15/8]` and next return window `(15/8, 17/8)`.
2. Across the anchor step `delta = 9/8 - Q in (929/5016, 1/4)`, fast old
   readers lap (`c * delta > 1`, `b * delta > 3`), and `f`/`x` have no fixed
   upper bound so they may also lap. No old reader is assumed clear at `9/8`
   without an explicit phase proof (a conditional exact-phase clearance lemma
   for `x` is given separately).
3. Tail-state-free: at `9/8`, either `LonelyAt ds (9/8)` (positive isolation)
   or an actual non-anchor opening `V1 in (9/8, 11/8)` is selected with both
   `v1` and `1` clear there.
4. Under `NoSecondClear ds` (supplied directly by `¬SavedBandClearPoint g`,
   the exact same normalized tail hypothesis), the paid `ComparableTailFirstMoves`
   + `TailThirdHandover` three-handover mechanism re-fires verbatim on the
   shifted window `(9/8, 15/8)` (`9/8 -> V1 -> V2 -> V3 < 15/8`).

V2 (2026-12-04): diagnostic-led repair of the V1 kernel errors at 328:63,
329:63 and 331:62. Root cause: in `second_window_forced_three_handovers` the
second and third `actual_step_at_no_second_clear` obtains left the implicit
instant `P` to two delayed `by linarith` holes; those holes failed (the log's
bare `Linarith.normalizeDenominatorsLHS` internal error and the rejected axiom
entry in the printed footprints), and the in-way facts came out bound at the instant
`9/8` instead of `V1` (resp. `V2`), crossing the instant names. V2 pins the
instant with explicitly typed `have` bounds before each obtain. Every
statement is unchanged from V1; V1 stays on disk unchanged.
V3 (root, 2026-12-04): one line. `hlo3` now states the bound the statement of
`actual_step_at_no_second_clear` asks for, `(9:ℝ)/8 ≤ V2`; the worker's V2 (kept in
its scratch directory) wrote `V1 ≤ V2` there. No other change. -/
namespace N8Review.ZCodeTailKAnchorAfterDec4V3
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailThirdHandover
open N8Review.ZCodeTailKOneActiveDec4CoreV2
open N8Review.ZCodeTailKOneActiveBeyondW1Dec4V1

/-- Exclusion of lonely instants on the second anchor window `[9/8, 15/8]`,
supplied directly by `¬SavedBandClearPoint g`. -/
def NoSecondClear (ds : Finset ℝ) : Prop :=
  ∀ R : ℝ, 9 ≤ R → R ≤ 15 → ¬LonelyAt ds (R / 8)

/-- `¬SavedBandClearPoint g` supplies `NoSecondClear` on `Finset.univ.image g`,
mirroring `saved_noBand_supplies_first_clear_exclusion`. -/
theorem saved_noBand_supplies_second_clear_exclusion (g : Fin 7 → ℝ)
    (h : ¬SavedBandClearPoint g) :
    NoSecondClear (Finset.univ.image g) := by
  intro R hlo hhi hc
  apply h
  refine ⟨R, by linarith only [hlo], hhi, Or.inr hlo, ?_⟩
  intro i
  exact hc (g i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- The anchor reader `1` is clear at its own opening instant `9 / 8`
(scaled phase `1 + 1 / 8` sits on the closed clear-window edge). -/
theorem one_clear_at_nine_eighths : ¬InWay (1 : ℝ) ((9 : ℝ) / 8) := by
  apply not_inWay_iff.mpr
  apply clear_of_window (1 : ℤ)
  · norm_num
  · norm_num

/-- Uniform anchor own-opening mechanism at every integer label `k`: on the
open window `(k - 1/8, k + 1/8)` the anchor is active and its next opening is
exactly `k + 1/8`. Label `k = 1` is `9/8`; label `k = 2` is `17/8`. -/
theorem anchor_label_window {t : ℝ} {k : ℤ}
    (hlo : (k : ℝ) - 1 / 8 < t) (hhi : t < (k : ℝ) + 1 / 8) :
    InWay (1 : ℝ) t ∧ nextOpening (1 : ℝ) t = (k : ℝ) + 1 / 8 := by
  have hnear : |(1 : ℝ) * t - (k : ℝ)| < 1 / 8 := by
    rw [abs_lt]
    constructor <;> linarith only [hlo, hhi]
  have hw : InWay (1 : ℝ) t :=
    lt_of_le_of_lt (Fresh.Cascade.distInt_le ((1 : ℝ) * t) k) hnear
  have hop : nextOpening (1 : ℝ) t = (k : ℝ) + 1 / 8 := by
    rw [nextOpening_eq hnear, div_one]
  exact ⟨hw, hop⟩

/-- Uniform anchor clear window: on `[k + 1/8, k + 7/8]` the anchor is clear.
For `k = 1` this is `[9/8, 15/8]`, the whole following lap. -/
theorem anchor_clear_label_window (t : ℝ) (k : ℤ)
    (hlo : (k : ℝ) + 1 / 8 ≤ t) (hhi : t ≤ (k : ℝ) + 7 / 8) : ¬InWay (1 : ℝ) t := by
  apply not_inWay_iff.mpr
  apply clear_of_window k
  · linarith only [hlo]
  · linarith only [hhi]

/-- Transfer at the producer's anchor opening: with `Q in (7/8, 9/8)`,
`nextOpening 1 Q = 9/8` and anchor `1` is clear at `9/8`. -/
theorem anchor_clear_at_own_opening {Q : ℝ} (hQ78 : 7 / 8 < Q) (hQ98 : Q < (9 : ℝ) / 8) :
    nextOpening (1 : ℝ) Q = (9 : ℝ) / 8 ∧ ¬InWay (1 : ℝ) ((9 : ℝ) / 8) := by
  obtain ⟨_, hopen⟩ := anchor_one_inWay_and_nextOpening hQ78 hQ98
  have hclear : ¬InWay (1 : ℝ) (nextOpening (1 : ℝ) Q) := not_inWay_at_nextOpening (by norm_num)
  rw [hopen] at hclear
  exact ⟨hopen, hclear⟩

/-- Any reader active at BOTH `Q` and `9/8` during `IsMove ds Q (9/8)` must
obey `3 < v` and keep anchor `1` clear at `nextOpening v (9/8)`, directly by
paid `TailThirdHandover.returned_second_excludes_first`. -/
theorem active_at_Q_and_9_8_forces_gt_3 {ds : Finset ℝ} {v Q : ℝ}
    (hv : 0 < v) (hvmem : v ∈ ds)
    (hQ78 : 7 / 8 < Q) (hQ98 : Q < (9 : ℝ) / 8)
    (hwvQ : InWay v Q) (hmQ : IsMove ds Q ((9 : ℝ) / 8))
    (hwv98 : InWay v ((9 : ℝ) / 8)) :
    3 < v ∧ ¬InWay (1 : ℝ) (nextOpening v ((9 : ℝ) / 8)) := by
  obtain ⟨hw1Q, hopen1⟩ := anchor_one_inWay_and_nextOpening hQ78 hQ98
  have hm1 : IsMove ds Q (nextOpening (1 : ℝ) Q) := by simpa only [hopen1] using hmQ
  have hwv' : InWay v (nextOpening (1 : ℝ) Q) := by simpa only [hopen1] using hwv98
  have hret := returned_second_excludes_first
    (by norm_num : (0 : ℝ) < 1) hv hvmem hw1Q hwvQ hm1 hwv'
  have h3 : 3 < v := by linarith only [hret.1]
  have hcl : ¬InWay (1 : ℝ) (nextOpening v ((9 : ℝ) / 8)) := by
    simpa only [hopen1] using hret.2
  exact ⟨h3, hcl⟩

/-- During the anchor step `delta = 9/8 - Q` (with producer leaf bound
`Q < 2357/2508`), `c` advances strictly more than one full normalized lap:
`(19/3) * (929/5016) = 17651/15048 > 1`. -/
theorem c_lap_advance {c Q : ℝ} (hc19 : 19 / 3 < c) (hQhi : Q < 2357 / 2508) :
    (1 : ℝ) < c * ((9 : ℝ) / 8 - Q) := by
  have hlo : (929 : ℝ) / 5016 < (9 : ℝ) / 8 - Q := by linarith only [hQhi]
  have hpos : 0 < (9 : ℝ) / 8 - Q := by linarith only [hlo]
  have hnum : (1 : ℝ) < (19 : ℝ) / 3 * (929 / 5016) := by norm_num
  have hs1 := mul_lt_mul_of_pos_left hlo (by norm_num : (0 : ℝ) < (19 : ℝ) / 3)
  have hs2 := mul_lt_mul_of_pos_right hc19 hpos
  linarith only [hnum, hs1, hs2]

/-- During the anchor step, `b` advances strictly more than three full
normalized laps: `19 * (929/5016) = 17651/5016 > 3`. -/
theorem b_lap_advance {b Q : ℝ} (hb19 : 19 < b) (hQhi : Q < 2357 / 2508) :
    (3 : ℝ) < b * ((9 : ℝ) / 8 - Q) := by
  have hlo : (929 : ℝ) / 5016 < (9 : ℝ) / 8 - Q := by linarith only [hQhi]
  have hpos : 0 < (9 : ℝ) / 8 - Q := by linarith only [hlo]
  have hnum : (3 : ℝ) < 19 * (929 / 5016) := by norm_num
  have hs1 := mul_lt_mul_of_pos_left hlo (by norm_num : (0 : ℝ) < 19)
  have hs2 := mul_lt_mul_of_pos_right hb19 hpos
  linarith only [hnum, hs1, hs2]

/-- Exact anchor-step ledger from the producer leaf bound `Q < 2357/2508`:
`9/8 - Q in (929/5016, 1/4)`, `c` completes more than one full lap, and `b`
completes more than three full laps. -/
theorem anchor_step_bounds {b c Q : ℝ}
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hQ78 : 7 / 8 < Q) (hQhi : Q < 2357 / 2508) :
    (929 : ℝ) / 5016 < (9 : ℝ) / 8 - Q ∧
    (9 : ℝ) / 8 - Q < 1 / 4 ∧
    (1 : ℝ) < c * ((9 : ℝ) / 8 - Q) ∧
    (3 : ℝ) < b * ((9 : ℝ) / 8 - Q) := by
  have hlo : (929 : ℝ) / 5016 < (9 : ℝ) / 8 - Q := by linarith only [hQhi]
  have hhi : (9 : ℝ) / 8 - Q < 1 / 4 := by linarith only [hQ78]
  exact ⟨hlo, hhi, c_lap_advance hc19 hQhi, b_lap_advance hb19 hQhi⟩

/-- Integer-label transport along the actual event history: a reader with exact
own-opening phase `s * U = N + 1/8` at `U <= Q < T` has scaled phase
`N + 1/8 + s * (Q - U) + s * (T - Q)` at `T`. -/
theorem reader_label_transport {s U Q T : ℝ} {N : ℤ}
    (hs : 0 < s) (hU : s * U = (N : ℝ) + 1 / 8) (hUQ : U ≤ Q) (hQT : Q < T) :
    s * T = (N : ℝ) + 1 / 8 + s * (Q - U) + s * (T - Q) ∧
      0 ≤ s * (Q - U) ∧ 0 < s * (T - Q) := by
  have hid : s * T = s * U + s * (Q - U) + s * (T - Q) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hid, hU]
  · exact mul_nonneg hs.le (sub_nonneg.mpr hUQ)
  · exact mul_pos hs (sub_pos.mpr hQT)

/-- Exact phase ledger for `x` at `9/8` from its producer own-opening
identity `x * J = Nx + 1/8`. Because `x * (9/8 - Q)` scales with `x`, `x` is
NOT claimed clear unconditionally at `9/8`; clearance holds on the exact
conditional phase face `x * (9/8 - J) < 3/4`. -/
theorem x_phase_ledger_at_anchor_opening {x J Q : ℝ} {Nx : ℤ}
    (hx : 0 < x) (hJ : x * J = (Nx : ℝ) + 1 / 8)
    (hJQ : J ≤ Q) (hQ78 : 7 / 8 < Q) (hQ98 : Q < (9 : ℝ) / 8) :
    x * ((9 : ℝ) / 8) = (Nx : ℝ) + 1 / 8 + x * (Q - J) + x * ((9 : ℝ) / 8 - Q) ∧
      0 ≤ x * (Q - J) ∧ 0 < x * ((9 : ℝ) / 8 - Q) ∧
      x * ((9 : ℝ) / 8 - Q) < x / 4 ∧
      (x * ((9 : ℝ) / 8 - J) < 3 / 4 → ¬InWay x ((9 : ℝ) / 8)) := by
  have hhi : (9 : ℝ) / 8 - Q < 1 / 4 := by linarith only [hQ78]
  have hled := reader_label_transport hx hJ hJQ hQ98
  have hltJ : J < (9 : ℝ) / 8 := lt_of_le_of_lt hJQ hQ98
  refine ⟨hled.1, hled.2.1, hled.2.2, ?_, ?_⟩
  · have hmul := mul_lt_mul_of_pos_left hhi hx
    linarith only [hmul]
  · intro hsmall
    exact clear_after_own_exit hx hltJ hJ hsmall

/-- Tail-state-free next step at `9/8`: either `9/8` is lonely (actual
positive isolation), or an actual non-anchor reader `v in ds` (`v != 1`) is
selected with `9/8 < nextOpening v (9/8) < 11/8`, and both `v` and anchor `1`
are clear at `nextOpening v (9/8)`. Active-only selection; ties retained. -/
theorem anchor_step_or_isolation {ds : Finset ℝ}
    (hmin : ∀ u ∈ ds, (1 : ℝ) ≤ u) :
    LonelyAt ds ((9 : ℝ) / 8) ∨
      ∃ v ∈ ds, InWay v ((9 : ℝ) / 8) ∧ IsMove ds ((9 : ℝ) / 8) (nextOpening v ((9 : ℝ) / 8)) ∧
        v ≠ (1 : ℝ) ∧
        (9 : ℝ) / 8 < nextOpening v ((9 : ℝ) / 8) ∧
        nextOpening v ((9 : ℝ) / 8) < (11 : ℝ) / 8 ∧
        ¬InWay v (nextOpening v ((9 : ℝ) / 8)) ∧
        ¬InWay (1 : ℝ) (nextOpening v ((9 : ℝ) / 8)) := by
  rcases step_or_lonely ds ((9 : ℝ) / 8) with hl | ⟨v, hv, hwv, hmv⟩
  · exact Or.inl hl
  · have hb : 0 < v := by linarith only [hmin v hv]
    have hv1 : v ≠ (1 : ℝ) := by
      intro he
      subst v
      exact one_clear_at_nine_eighths hwv
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = nextOpening v ((9 : ℝ) / 8) := ⟨nextOpening v ((9 : ℝ) / 8), rfl⟩
    obtain ⟨_, _, hgt, hgap⟩ := own_opening_phase hb hwv hV
    have hle1 : (1 : ℝ) ≤ v := hmin v hv
    have h1gap : (1 : ℝ) * (V - (9 : ℝ) / 8) ≤ v * (V - (9 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_right hle1 (by linarith only [hgt])
    have hlt : V < (11 : ℝ) / 8 := by linarith only [h1gap, hgap]
    have hclearv : ¬InWay v V := by rw [hV]; exact not_inWay_at_nextOpening hb
    have hclear1 : ¬InWay (1 : ℝ) V := by
      exact anchor_clear_label_window V (1 : ℤ)
        (by push_cast; linarith only [hgt]) (by push_cast; linarith only [hlt])
    refine Or.inr ⟨v, hv, hwv, hmv, hv1, ?_, ?_, ?_, ?_⟩
    · simpa only [← hV] using hgt
    · simpa only [← hV] using hlt
    · simpa only [← hV] using hclearv
    · simpa only [← hV] using hclear1

/-- Under `NoSecondClear ds`, any instant `P in [9/8, 15/8]` has an actual
active maximum-selected reader. -/
theorem actual_step_at_no_second_clear {ds : Finset ℝ}
    (hno2 : NoSecondClear ds) {P : ℝ}
    (hlo : (9 : ℝ) / 8 ≤ P) (hhi : P ≤ (15 : ℝ) / 8) :
    ∃ q ∈ ds, InWay q P ∧ IsMove ds P (nextOpening q P) := by
  have hnot : ¬LonelyAt ds P := by
    have hh := hno2 (8 * P) (by linarith only [hlo]) (by linarith only [hhi])
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)] using hh
  rcases step_or_lonely ds P with hl | hstep
  · exact (hnot hl).elim
  · exact hstep

/-- Shifted-phase version of the paid repeated-first late-fresh mechanism
(`TailThirdHandover.repeated_first_late_fresh`), valid at any starting time
`T` (in particular at the anchor's shifted opening `T = 9/8`). -/
theorem repeated_first_late_fresh_at {ds : Finset ℝ} {T v1 v2 : ℝ}
    (hv1 : 0 < v1) (hv2 : 0 < v2) (hv2m : v2 ∈ ds) (hw1 : InWay v1 T)
    (hm1 : IsMove ds T (nextOpening v1 T))
    (hw2 : InWay v2 (nextOpening v1 T))
    (hw1ret : InWay v1 (nextOpening v2 (nextOpening v1 T))) :
    3 * v2 < v1 ∧ ¬InWay v2 T ∧
      ∃ K : ℤ, (K : ℝ) + 19 / 24 < v2 * T ∧ v2 * T ≤ (K : ℝ) + 7 / 8 ∧
        |v2 * nextOpening v1 T - ((K : ℝ) + 1)| < 1 / 8 := by
  obtain ⟨V1, hV1⟩ : ∃ V1 : ℝ, V1 = nextOpening v1 T := ⟨nextOpening v1 T, rfl⟩
  obtain ⟨V2, hV2⟩ : ∃ V2 : ℝ, V2 = nextOpening v2 V1 := ⟨nextOpening v2 V1, rfl⟩
  have hw2' : InWay v2 V1 := by simpa only [← hV1] using hw2
  have hw1ret' : InWay v1 V2 := by simpa only [← hV1, ← hV2] using hw1ret
  obtain ⟨_, hv1V1, hTV1, hv1gap⟩ := own_opening_phase hv1 hw1 hV1
  obtain ⟨_, _, hV1V2, hv2gap⟩ := own_opening_phase hv2 hw2' hV2
  have hret : 3 / 4 < v1 * (V2 - V1) := own_opening_return hv1 hV1V2 hv1V1 hw1ret'
  have hret' : (3 : ℝ) / (4 * 1) < v1 * (V2 - V1) := by linarith only [hret]
  have hslow1 : 3 * v2 < 1 * v1 := speed_ratio_from_interval (sub_pos.mpr hV1V2)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3) hret' hv2gap
  have hslow : 3 * v2 < v1 := by linarith only [hslow1]
  have hdelta : v2 * (V1 - T) < 1 / 12 := by
    have h := scaled_gap_mul (a := v2) (b := v1) (p := 1) (q := 3)
      hTV1 (by norm_num) (by norm_num) hslow1 hv1gap
    norm_num at h
    exact h
  obtain ⟨L, hL⟩ := exists_near_int hw2'
  have hphase := abs_lt.mp hL
  have hsum : v2 * V1 = v2 * T + v2 * (V1 - T) := by ring
  have hlow : (L : ℝ) - 5 / 24 < v2 * T := by linarith only [hphase.1, hdelta, hsum]
  have hupper : v2 * T ≤ (L : ℝ) - 1 / 8 := by
    by_contra hn
    have hlo : (L : ℝ) - 1 / 8 < v2 * T := lt_of_not_ge hn
    have hpos : 0 < v2 * (V1 - T) := mul_pos hv2 (sub_pos.mpr hTV1)
    have hhi : v2 * T < (L : ℝ) + 1 / 8 := by linarith only [hphase.2, hsum, hpos]
    have hnear : |v2 * T - (L : ℝ)| < 1 / 8 := by
      rw [abs_lt]
      constructor <;> linarith only [hlo, hhi]
    have hwT : InWay v2 T := lt_of_le_of_lt (Fresh.Cascade.distInt_le (v2 * T) L) hnear
    have heq : nextOpening v2 T = V2 := by
      rw [nextOpening_eq hnear, hV2, nextOpening_eq hL]
    have hmax : nextOpening v2 T ≤ V1 := by
      have hm := actual_max_opening hm1 hv2m hwT
      simpa only [← hV1] using hm
    rw [heq] at hmax
    linarith only [hV1V2, hmax]
  have hclear : ¬InWay v2 T := by
    apply not_inWay_iff.mpr
    exact clear_of_window (L - 1) (by push_cast; linarith only [hlow])
      (by push_cast; linarith only [hupper])
  refine ⟨hslow, hclear, L - 1, by push_cast; linarith only [hlow],
    by push_cast; linarith only [hupper], ?_⟩
  simpa only [← hV1, Int.cast_sub, Int.cast_one, sub_add_cancel] using hL

/-- Exact re-firing of the paid `ComparableTailFirstMoves` + `TailThirdHandover`
three-handover mechanism on the shifted second anchor window `(9/8, 15/8)`
under `NoSecondClear ds`: forces three consecutive non-anchor actual moves
`9/8 -> V1 -> V2 -> V3 < 15/8` with the exact same third-setter split. -/
theorem second_window_forced_three_handovers
    {ds : Finset ℝ} (hno2 : NoSecondClear ds)
    (hmin : ∀ u ∈ ds, (1 : ℝ) ≤ u) :
    ∃ v1 ∈ ds, ∃ v2 ∈ ds, ∃ v3 ∈ ds,
      let V1 := nextOpening v1 ((9 : ℝ) / 8)
      let V2 := nextOpening v2 V1
      let V3 := nextOpening v3 V2
      v1 ≠ 1 ∧ v2 ≠ 1 ∧ v3 ≠ 1 ∧ v1 ≠ v2 ∧ v3 ≠ v2 ∧
      InWay v1 ((9 : ℝ) / 8) ∧ InWay v2 V1 ∧ InWay v3 V2 ∧
      IsMove ds ((9 : ℝ) / 8) V1 ∧ IsMove ds V1 V2 ∧ IsMove ds V2 V3 ∧
      (9 : ℝ) / 8 < V1 ∧ V1 < (11 : ℝ) / 8 ∧
      V1 < V2 ∧ V2 < (13 : ℝ) / 8 ∧
      V2 < V3 ∧ V3 < (15 : ℝ) / 8 ∧
      ¬InWay (1 : ℝ) V1 ∧ ¬InWay (1 : ℝ) V2 ∧ ¬InWay (1 : ℝ) V3 ∧
      (InWay v2 ((9 : ℝ) / 8) → 3 * v1 < v2 ∧ ¬InWay v1 V2 ∧ v3 ≠ v1) ∧
      ((v3 ≠ v1 ∧ v3 ≠ v2) ∨
       (v3 = v1 ∧ 3 * v2 < v1 ∧ ¬InWay v2 ((9 : ℝ) / 8) ∧
        ∃ K : ℤ, (K : ℝ) + 19 / 24 < v2 * ((9 : ℝ) / 8) ∧
          v2 * ((9 : ℝ) / 8) ≤ (K : ℝ) + 7 / 8 ∧
          |v2 * V1 - ((K : ℝ) + 1)| < 1 / 8)) := by
  obtain ⟨v1, hv1m, hw1, hm1⟩ :=
    actual_step_at_no_second_clear hno2 le_rfl (by norm_num)
  have hv1pos : 0 < v1 := by linarith only [hmin v1 hv1m]
  have hv1ne1 : v1 ≠ 1 := by intro he; subst v1; exact one_clear_at_nine_eighths hw1
  obtain ⟨V1, hV1⟩ : ∃ V1 : ℝ, V1 = nextOpening v1 ((9 : ℝ) / 8) :=
    ⟨nextOpening v1 ((9 : ℝ) / 8), rfl⟩
  obtain ⟨_, _, h98V1, hgap1⟩ := own_opening_phase hv1pos hw1 hV1
  have h1g1 : (1 : ℝ) * (V1 - (9 : ℝ) / 8) ≤ v1 * (V1 - (9 : ℝ) / 8) :=
    mul_le_mul_of_nonneg_right (hmin v1 hv1m) (by linarith only [h98V1])
  have hV1hi : V1 < (11 : ℝ) / 8 := by linarith only [h1g1, hgap1]
  have hclV1_v1 : ¬InWay v1 V1 := by rw [hV1]; exact not_inWay_at_nextOpening hv1pos
  have hclV1_1 : ¬InWay (1 : ℝ) V1 :=
    anchor_clear_label_window V1 (1 : ℤ)
      (by push_cast; linarith only [h98V1]) (by push_cast; linarith only [hV1hi])
  have hlo2 : (9 : ℝ) / 8 ≤ V1 := by linarith only [h98V1]
  have hhi2 : V1 ≤ (15 : ℝ) / 8 := by linarith only [hV1hi]
  obtain ⟨v2, hv2m, hw2, hm2⟩ := actual_step_at_no_second_clear hno2 hlo2 hhi2
  have hv2pos : 0 < v2 := by linarith only [hmin v2 hv2m]
  have hv2ne1 : v2 ≠ 1 := by intro he; subst v2; exact hclV1_1 hw2
  have hv12 : v1 ≠ v2 := by intro he; subst v2; exact hclV1_v1 hw2
  obtain ⟨V2, hV2⟩ : ∃ V2 : ℝ, V2 = nextOpening v2 V1 := ⟨nextOpening v2 V1, rfl⟩
  obtain ⟨_, _, hV1V2, hgap2⟩ := own_opening_phase hv2pos hw2 hV2
  have h1g2 : (1 : ℝ) * (V2 - V1) ≤ v2 * (V2 - V1) :=
    mul_le_mul_of_nonneg_right (hmin v2 hv2m) (by linarith only [hV1V2])
  have hV2hi : V2 < (13 : ℝ) / 8 := by linarith only [hV1hi, h1g2, hgap2]
  have hclV2_v2 : ¬InWay v2 V2 := by rw [hV2]; exact not_inWay_at_nextOpening hv2pos
  have hclV2_1 : ¬InWay (1 : ℝ) V2 :=
    anchor_clear_label_window V2 (1 : ℤ)
      (by push_cast; linarith only [h98V1, hV1V2]) (by push_cast; linarith only [hV2hi])
  have hlo3 : (9 : ℝ) / 8 ≤ V2 := by linarith only [h98V1, hV1V2]
  have hhi3 : V2 ≤ (15 : ℝ) / 8 := by linarith only [hV2hi]
  obtain ⟨v3, hv3m, hw3, hm3⟩ := actual_step_at_no_second_clear hno2 hlo3 hhi3
  have hv3pos : 0 < v3 := by linarith only [hmin v3 hv3m]
  have hv3ne1 : v3 ≠ 1 := by intro he; subst v3; exact hclV2_1 hw3
  have hv32 : v3 ≠ v2 := by intro he; subst v3; exact hclV2_v2 hw3
  obtain ⟨V3, hV3⟩ : ∃ V3 : ℝ, V3 = nextOpening v3 V2 := ⟨nextOpening v3 V2, rfl⟩
  obtain ⟨_, _, hV2V3, hgap3⟩ := own_opening_phase hv3pos hw3 hV3
  have h1g3 : (1 : ℝ) * (V3 - V2) ≤ v3 * (V3 - V2) :=
    mul_le_mul_of_nonneg_right (hmin v3 hv3m) (by linarith only [hV2V3])
  have hV3hi : V3 < (15 : ℝ) / 8 := by linarith only [hV2hi, h1g3, hgap3]
  have hclV3_1 : ¬InWay (1 : ℝ) V3 :=
    anchor_clear_label_window V3 (1 : ℤ)
      (by push_cast; linarith only [h98V1, hV1V2, hV2V3]) (by push_cast; linarith only [hV3hi])
  have hw2' : InWay v2 (nextOpening v1 ((9 : ℝ) / 8)) := by simpa only [← hV1] using hw2
  have hw3' : InWay v3 (nextOpening v2 (nextOpening v1 ((9 : ℝ) / 8))) := by
    simpa only [← hV1, ← hV2] using hw3
  have hret : InWay v2 ((9 : ℝ) / 8) →
      3 * v1 < v2 ∧ ¬InWay v1 (nextOpening v2 (nextOpening v1 ((9 : ℝ) / 8))) ∧ v3 ≠ v1 := by
    intro hw2T
    have hh := returned_second_excludes_first hv1pos hv2pos hv2m hw1 hw2T hm1 hw2'
    refine ⟨hh.1, hh.2, ?_⟩
    intro heq
    subst v3
    exact hh.2 hw3'
  refine ⟨v1, hv1m, v2, hv2m, v3, hv3m, hv1ne1, hv2ne1, hv3ne1, hv12, hv32,
    hw1, hw2', hw3', hm1, by simpa only [← hV1] using hm2,
    by simpa only [← hV1, ← hV2] using hm3,
    by simpa only [← hV1] using h98V1, by simpa only [← hV1] using hV1hi,
    by simpa only [← hV1, ← hV2] using hV1V2, by simpa only [← hV1, ← hV2] using hV2hi,
    by simpa only [← hV1, ← hV2, ← hV3] using hV2V3,
    by simpa only [← hV1, ← hV2, ← hV3] using hV3hi,
    by simpa only [← hV1] using hclV1_1,
    by simpa only [← hV1, ← hV2] using hclV2_1,
    by simpa only [← hV1, ← hV2, ← hV3] using hclV3_1,
    hret, ?_⟩
  by_cases hv31 : v3 = v1
  · right
    have hw1ret : InWay v1 (nextOpening v2 (nextOpening v1 ((9 : ℝ) / 8))) := hv31 ▸ hw3'
    obtain ⟨hslow, hfresh, K, hlo, hhi, hcap⟩ :=
      repeated_first_late_fresh_at hv1pos hv2pos hv2m hw1 hm1 hw2' hw1ret
    exact ⟨hv31, hslow, hfresh, K, hlo, hhi, hcap⟩
  · exact Or.inl ⟨hv31, hv32⟩

/-- Main tail-state-free theorem from the exact producer leaf data of the
A1/A2/A3 anchor branch (`7/8 < Q < 2357/2508`, `InWay 1 Q`, `IsMove ds Q (9/8)`):
derives the anchor opening/clearance identities, next return window `(15/8, 17/8)`,
exact anchor-step lap advances (`c * delta > 1`, `b * delta > 3`), tie-retaining
max transfer at `Q`, `returned_second` consequence for any reader active at both
`Q` and `9/8`, and the honest next-step disjunction at `9/8` (isolation or
non-anchor move into `(9/8, 11/8)`). -/
theorem anchor_return_continues_after_leaves
    {ds : Finset ℝ} {b c K Q : ℝ}
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hmin : ∀ u ∈ ds, (1 : ℝ) ≤ u)
    (hKlo : 1 / 8 < K) (hKP : K ≤ Q)
    (hQ78 : 7 / 8 < Q) (hQhi : Q < 2357 / 2508)
    (hw1Q : InWay (1 : ℝ) Q) (hmQ : IsMove ds Q ((9 : ℝ) / 8)) :
    1 / 8 < K ∧ K ≤ Q ∧ 7 / 8 < Q ∧ Q < 2357 / 2508 ∧ Q < (9 : ℝ) / 8 ∧
    InWay (1 : ℝ) Q ∧ IsMove ds Q ((9 : ℝ) / 8) ∧
    nextOpening (1 : ℝ) Q = (9 : ℝ) / 8 ∧
    ¬InWay (1 : ℝ) ((9 : ℝ) / 8) ∧
    ((929 : ℝ) / 5016 < (9 : ℝ) / 8 - Q ∧ (9 : ℝ) / 8 - Q < 1 / 4) ∧
    (1 : ℝ) < c * ((9 : ℝ) / 8 - Q) ∧
    (3 : ℝ) < b * ((9 : ℝ) / 8 - Q) ∧
    (∀ w ∈ ds, InWay w Q → nextOpening w Q ≤ (9 : ℝ) / 8) ∧
    (∀ w ∈ ds, InWay w Q → InWay w ((9 : ℝ) / 8) →
      3 < w ∧ ¬InWay (1 : ℝ) (nextOpening w ((9 : ℝ) / 8))) ∧
    (∀ t : ℝ, (9 : ℝ) / 8 ≤ t → t ≤ (15 : ℝ) / 8 → ¬InWay (1 : ℝ) t) ∧
    (∀ t : ℝ, (15 : ℝ) / 8 < t → t < (17 : ℝ) / 8 →
      InWay (1 : ℝ) t ∧ nextOpening (1 : ℝ) t = (17 : ℝ) / 8) ∧
    (LonelyAt ds ((9 : ℝ) / 8) ∨
      ∃ v ∈ ds, InWay v ((9 : ℝ) / 8) ∧ IsMove ds ((9 : ℝ) / 8) (nextOpening v ((9 : ℝ) / 8)) ∧
        v ≠ (1 : ℝ) ∧
        (9 : ℝ) / 8 < nextOpening v ((9 : ℝ) / 8) ∧
        nextOpening v ((9 : ℝ) / 8) < (11 : ℝ) / 8 ∧
        ¬InWay v (nextOpening v ((9 : ℝ) / 8)) ∧
        ¬InWay (1 : ℝ) (nextOpening v ((9 : ℝ) / 8))) := by
  have hQ98 : Q < (9 : ℝ) / 8 := by linarith only [hQhi]
  have hopen := anchor_clear_at_own_opening hQ78 hQ98
  have hsb := anchor_step_bounds hb19 hc19 hQ78 hQhi
  refine ⟨hKlo, hKP, hQ78, hQhi, hQ98, hw1Q, hmQ, hopen.1, hopen.2,
    ⟨hsb.1, hsb.2.1⟩, hsb.2.2.1, hsb.2.2.2, ?_, ?_, ?_, ?_, anchor_step_or_isolation hmin⟩
  · intro w hwmem hwQ
    exact actual_max_opening hmQ hwmem hwQ
  · intro w hwmem hwQ hw98
    have hwpos : 0 < w := by linarith only [hmin w hwmem]
    exact active_at_Q_and_9_8_forces_gt_3 hwpos hwmem hQ78 hQ98 hwQ hmQ hw98
  · intro t ht1 ht2
    exact anchor_clear_label_window t (1 : ℤ)
      (by push_cast; linarith only [ht1]) (by push_cast; linarith only [ht2])
  · intro t ht1 ht2
    have h2lo : ((2 : ℤ) : ℝ) - 1 / 8 < t := by push_cast; linarith only [ht1]
    have h2hi : t < ((2 : ℤ) : ℝ) + 1 / 8 := by push_cast; linarith only [ht2]
    obtain ⟨hway, hop⟩ := anchor_label_window h2lo h2hi
    have heq : ((2 : ℤ) : ℝ) + 1 / 8 = (17 : ℝ) / 8 := by norm_num
    rw [heq] at hop
    exact ⟨hway, hop⟩

/-- Normalized-tail continuation after an A1/A2/A3 anchor return: combines
`anchor_return_continues_after_leaves` with `saved_noBand_supplies_second_clear_exclusion`
and `second_window_forced_three_handovers` on `ds = Finset.univ.image g`. -/
theorem anchor_return_normalized_second_window_continuation
    (g : Fin 7 → ℝ) (pin : g 0 = 1) (ordered : Monotone g)
    (noBand : ¬SavedBandClearPoint g)
    {b c K Q : ℝ} (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hKlo : 1 / 8 < K) (hKP : K ≤ Q)
    (hQ78 : 7 / 8 < Q) (hQhi : Q < 2357 / 2508)
    (hw1Q : InWay (1 : ℝ) Q) (hmQ : IsMove (Finset.univ.image g) Q ((9 : ℝ) / 8)) :
    let ds := Finset.univ.image g
    nextOpening (1 : ℝ) Q = (9 : ℝ) / 8 ∧
    ¬InWay (1 : ℝ) ((9 : ℝ) / 8) ∧
    (1 : ℝ) < c * ((9 : ℝ) / 8 - Q) ∧
    (3 : ℝ) < b * ((9 : ℝ) / 8 - Q) ∧
    ∃ v1 ∈ ds, ∃ v2 ∈ ds, ∃ v3 ∈ ds,
      let V1 := nextOpening v1 ((9 : ℝ) / 8)
      let V2 := nextOpening v2 V1
      let V3 := nextOpening v3 V2
      v1 ≠ 1 ∧ v2 ≠ 1 ∧ v3 ≠ 1 ∧ v1 ≠ v2 ∧ v3 ≠ v2 ∧
      InWay v1 ((9 : ℝ) / 8) ∧ InWay v2 V1 ∧ InWay v3 V2 ∧
      IsMove ds ((9 : ℝ) / 8) V1 ∧ IsMove ds V1 V2 ∧ IsMove ds V2 V3 ∧
      (9 : ℝ) / 8 < V1 ∧ V1 < (11 : ℝ) / 8 ∧
      V1 < V2 ∧ V2 < (13 : ℝ) / 8 ∧
      V2 < V3 ∧ V3 < (15 : ℝ) / 8 ∧
      ¬InWay (1 : ℝ) V1 ∧ ¬InWay (1 : ℝ) V2 ∧ ¬InWay (1 : ℝ) V3 ∧
      (InWay v2 ((9 : ℝ) / 8) → 3 * v1 < v2 ∧ ¬InWay v1 V2 ∧ v3 ≠ v1) ∧
      ((v3 ≠ v1 ∧ v3 ≠ v2) ∨
       (v3 = v1 ∧ 3 * v2 < v1 ∧ ¬InWay v2 ((9 : ℝ) / 8) ∧
        ∃ K0 : ℤ, (K0 : ℝ) + 19 / 24 < v2 * ((9 : ℝ) / 8) ∧
          v2 * ((9 : ℝ) / 8) ≤ (K0 : ℝ) + 7 / 8 ∧
          |v2 * V1 - ((K0 : ℝ) + 1)| < 1 / 8)) := by
  have hmin : ∀ u ∈ Finset.univ.image g, (1 : ℝ) ≤ u := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    simpa only [pin] using ordered (Fin.zero_le i)
  have hno2 := saved_noBand_supplies_second_clear_exclusion g noBand
  have hbase := anchor_return_continues_after_leaves hb19 hc19 hmin
    hKlo hKP hQ78 hQhi hw1Q hmQ
  rcases hbase with ⟨_, _, _, _, _, _, _, hopen, hcl, _, hcLap, hbLap, _⟩
  have h3 := second_window_forced_three_handovers hno2 hmin
  exact ⟨hopen, hcl, hcLap, hbLap, h3⟩

#print axioms NoSecondClear
#print axioms saved_noBand_supplies_second_clear_exclusion
#print axioms one_clear_at_nine_eighths
#print axioms anchor_label_window
#print axioms anchor_clear_label_window
#print axioms anchor_clear_at_own_opening
#print axioms active_at_Q_and_9_8_forces_gt_3
#print axioms c_lap_advance
#print axioms b_lap_advance
#print axioms anchor_step_bounds
#print axioms reader_label_transport
#print axioms x_phase_ledger_at_anchor_opening
#print axioms anchor_step_or_isolation
#print axioms actual_step_at_no_second_clear
#print axioms repeated_first_late_fresh_at
#print axioms second_window_forced_three_handovers
#print axioms anchor_return_continues_after_leaves
#print axioms anchor_return_normalized_second_window_continuation
end N8Review.ZCodeTailKAnchorAfterDec4V3
