import Fresh.Cascade
import Fresh.Localisation
import ComparableTailFirstMovesV1

set_option maxHeartbeats 800000

/-! Core local-travel, clearance, and single-active speed-separation lemmas for
the comparable-tail `q = b`, `K = nextOpening b J` branch when exactly one of
`c` and `f` is active at `K` (and for general `f`-active `K`).
V2 fixes the two unconstrained-metavariable `scaled_gap_mul` calls in
`actual_history_c_active_K_separates_x` (by pre-typing `3 * c < 1 * b`) and
removes the unreachable `<;> ring` tactic warning in `speed_ratio_from_interval`.
V1 is preserved unchanged. -/
namespace N8Review.ZCodeTailKOneActiveDec4CoreV2
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves

/-- Extract exact integer phase, strict forward time, and own-opening travel
bound `s * (V - U) < 1 / 4` from `V = nextOpening s U`. -/
theorem own_opening_phase {s U V : ℝ} (hs : 0 < s) (hw : InWay s U)
    (hV : V = nextOpening s U) :
    ∃ N : ℤ, s * V = (N : ℝ) + 1 / 8 ∧ U < V ∧ s * (V - U) < 1 / 4 := by
  obtain ⟨N, hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s * V = (N : ℝ) + 1 / 8 := by
    rw [hV, nextOpening_eq hN]
    field_simp
  have hlt : U < V := by rw [hV]; exact lt_nextOpening hs hw
  have hgap : s * (V - U) < 1 / 4 := by
    rw [mul_sub, hopen]
    linarith only [habs.1]
  exact ⟨N, hopen, hlt, hgap⟩

/-- After an own opening at `s * U = N + 1 / 8`, any later active instant
requires more than `3 / 4` of a lap. -/
theorem own_opening_return {s U V : ℝ} {N : ℤ}
    (hs : 0 < s) (hUV : U < V) (hphase : s * U = (N : ℝ) + 1 / 8)
    (hreturn : InWay s V) : 3 / 4 < s * (V - U) := by
  obtain ⟨M, hM⟩ := exists_near_int hreturn
  have hMabs := abs_lt.mp hM
  have hMV : (N : ℝ) < (M : ℝ) := by
    have htime := mul_lt_mul_of_pos_left hUV hs
    linarith only [hMabs.2, hphase, htime]
  have hNM : N < M := by exact_mod_cast hMV
  have hMnat : N + 1 ≤ M := by omega
  have hMnatR : (N : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hMnat
  have hleft : (N : ℝ) + 7 / 8 < s * V := by linarith only [hMabs.1, hMnatR]
  rw [mul_sub, hphase]
  linarith only [hleft]

/-- Scale an opening gap `b * (V - U) < 1 / 4` by a strict rational speed ratio
`q * a < p * b` to get `a * (V - U) < p / (4 * q)`. -/
theorem scaled_gap_mul {a b p q U V : ℝ}
    (hUV : U < V) (hp : 0 < p) (hq : 0 < q)
    (hratio : q * a < p * b) (hgap : b * (V - U) < 1 / 4) :
    a * (V - U) < p / (4 * q) := by
  have hd : 0 < V - U := sub_pos.mpr hUV
  have hmul := mul_lt_mul_of_pos_right hratio hd
  have h1 : q * (a * (V - U)) < p * (b * (V - U)) := by
    simpa only [mul_assoc] using hmul
  have h2 : p * (b * (V - U)) < p * (1 / 4) := mul_lt_mul_of_pos_left hgap hp
  have h3 : q * (a * (V - U)) < p * (1 / 4) := lt_trans h1 h2
  have h4q : 0 < 4 * q := by linarith only [hq]
  rw [lt_div_iff₀ h4q]
  have heq : a * (V - U) * (4 * q) = 4 * (q * (a * (V - U))) := by ring
  rw [heq]
  linarith only [h3]

/-- Convert a speed lower bound `r < s` and own-opening travel bound
`s * (V - U) < 1 / 4` into the local time bound `V - U < 1 / (4 * r)`. -/
theorem time_gap_of_speed_lb {s r U V : ℝ}
    (hr : 0 < r) (hUV : U < V)
    (hlb : r < s) (hgap : s * (V - U) < 1 / 4) :
    V - U < 1 / (4 * r) := by
  have hd : 0 < V - U := sub_pos.mpr hUV
  have h1 : r * (V - U) < s * (V - U) := mul_lt_mul_of_pos_right hlb hd
  have h2 : r * (V - U) < 1 / 4 := lt_trans h1 hgap
  have h4r : 0 < 4 * r := by linarith only [hr]
  rw [lt_div_iff₀ h4r]
  have heq : (V - U) * (4 * r) = 4 * (r * (V - U)) := by ring
  rw [heq]
  linarith only [h2]

/-- Deduce a strict speed separation `q * x < p * s` from travel bounds
`q / (4 * p) < s * d` and `x * d < 1 / 4` over a positive interval `d > 0`. -/
theorem speed_ratio_from_interval {s x d p q : ℝ}
    (hd : 0 < d) (hp : 0 < p) (hq : 0 < q)
    (hsd : q / (4 * p) < s * d) (hxd : x * d < 1 / 4) :
    q * x < p * s := by
  have h1 : q * (x * d) < q * (1 / 4) := mul_lt_mul_of_pos_left hxd hq
  have h2 : p * (q / (4 * p)) < p * (s * d) := mul_lt_mul_of_pos_left hsd hp
  have hcancel : p * (q / (4 * p)) = q * (1 / 4) := by
    field_simp [hp.ne']
  rw [hcancel] at h2
  have h3 : (q * x) * d < (p * s) * d := by
    have hl : (q * x) * d = q * (x * d) := by ring
    have hr : (p * s) * d = p * (s * d) := by ring
    rw [hl, hr]
    exact lt_trans h1 h2
  by_contra hn
  have hle : p * s ≤ q * x := le_of_not_gt hn
  have hmul := mul_le_mul_of_nonneg_right hle hd.le
  linarith only [h3, hmul]

/-- After an own opening at `s * U = N + 1 / 8`, any later instant `V > U`
with `s * (V - U) < 3 / 4` keeps `s` strictly inside `[N + 1 / 8, N + 7 / 8]`
and therefore clear at `V`. -/
theorem clear_after_own_exit {s U V : ℝ} {N : ℤ}
    (hs : 0 < s) (hUV : U < V) (hphase : s * U = (N : ℝ) + 1 / 8)
    (hgap : s * (V - U) < 3 / 4) : ¬InWay s V := by
  have hpos : 0 < s * (V - U) := mul_pos hs (sub_pos.mpr hUV)
  have hV : s * V = (N : ℝ) + 1 / 8 + s * (V - U) := by
    linarith only [hphase, mul_sub s V U]
  apply not_inWay_iff.mpr
  apply clear_of_window N
  · linarith only [hV, hpos]
  · linarith only [hV, hgap]

/-- Anchor speed `1` is clear on the open first window `(1 / 8, 7 / 8)`. -/
theorem one_clear_of_bounds {P : ℝ} (hlo : 1 / 8 < P) (hhi : P < 7 / 8) :
    ¬InWay 1 P := by
  apply not_inWay_iff.mpr
  apply clear_of_window (0 : ℤ)
  · norm_num
    linarith only [hlo]
  · norm_num
    linarith only [hhi]

/-- Weak maximum comparison for an actual move: any active reader's next
opening is at most the selected move target (retaining ties). -/
theorem actual_max_opening {ds : Finset ℝ} {P Q s : ℝ}
    (hm : IsMove ds P Q) (hs : s ∈ ds) (hws : InWay s P) :
    nextOpening s P ≤ Q := by
  rcases hm with hfix | ⟨d, hd, hwd, heq, hmax⟩
  · exact (hfix.1 s hs hws).elim
  · exact hmax s hs hws

/-- Tail-state-free step alternative at any instant `P`: either `P` is lonely
(`LonelyAt ds P`), or some active reader achieves the actual maximum move. -/
theorem step_or_lonely (ds : Finset ℝ) (P : ℝ) :
    LonelyAt ds P ∨ ∃ q ∈ ds, InWay q P ∧ IsMove ds P (nextOpening q P) := by
  by_cases h : ∃ j ∈ ds, InWay j P
  · obtain ⟨j, hj, hwj⟩ := h
    rcases isMove_step ds P with hfix | ⟨q, hq, hwq, heq, hmax⟩
    · exact (hfix.1 j hj hwj).elim
    · exact Or.inr ⟨q, hq, hwq, Or.inr ⟨q, hq, hwq, rfl, by simpa only [heq] using hmax⟩⟩
  · left
    intro d hd
    exact not_inWay_iff.mp (fun hw => h ⟨d, hd, hw⟩)

/-- Under `NoFirstClear ds`, any instant `P ∈ (1 / 8, 7 / 8)` has an actual
active maximum-selected reader. -/
theorem actual_step_at_no_first_clear {ds : Finset ℝ}
    (hno : NoFirstClear ds) {P : ℝ} (hlo : 1 / 8 < P) (hhi : P < 7 / 8) :
    ∃ q ∈ ds, InWay q P ∧ IsMove ds P (nextOpening q P) := by
  have hnot : ¬LonelyAt ds P := by
    have hh := hno (8 * P) (by linarith only [hlo]) (by linarith only [hhi])
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)] using hh
  rcases step_or_lonely ds P with hl | hstep
  · exact (hnot hl).elim
  · exact hstep

/-- Single-active speed separation when `c` is active at `K`. Uses ONLY `c`'s
actual opening at `G` and the `G → H(b) → J(x) → K(b)` history; does NOT assume
`InWay f K` or `7 * f < 3 * c`. -/
theorem actual_history_c_active_K_separates_x
    {b c x F G H J K : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hx : 0 < x)
    (hcb : 3 * c < b)
    (hwCF : InWay c F) (hG : G = nextOpening c F)
    (hwBG : InWay b G) (hH : H = nextOpening b G)
    (hwxH : InWay x H) (hJ : J = nextOpening x H)
    (hwBJ : InWay b J) (hK : K = nextOpening b J)
    (hcK : InWay c K) :
    ¬InWay c H ∧ 7 * x < 3 * c := by
  obtain ⟨Nc, hcG, _, _⟩ := own_opening_phase hc hwCF hG
  obtain ⟨_, _, hGH, hbGH⟩ := own_opening_phase hb hwBG hH
  obtain ⟨_, _, hHJ, hxHJ⟩ := own_opening_phase hx hwxH hJ
  obtain ⟨_, _, hJK, hbJK⟩ := own_opening_phase hb hwBJ hK
  have hcb1 : 3 * c < 1 * b := by linarith only [hcb]
  have hcGH : c * (H - G) < 1 / 12 := by
    have h := scaled_gap_mul (a := c) (b := b) (p := 1) (q := 3)
      hGH (by norm_num) (by norm_num) hcb1 hbGH
    norm_num at h
    exact h
  have hcJK : c * (K - J) < 1 / 12 := by
    have h := scaled_gap_mul (a := c) (b := b) (p := 1) (q := 3)
      hJK (by norm_num) (by norm_num) hcb1 hbJK
    norm_num at h
    exact h
  have hcHclear : ¬InWay c H := clear_after_own_exit hc hGH hcG (by linarith only [hcGH])
  have hcGK : 3 / 4 < c * (K - G) :=
    own_opening_return hc (lt_trans hGH (lt_trans hHJ hJK)) hcG hcK
  have hsum : c * (K - G) = c * (H - G) + c * (J - H) + c * (K - J) := by ring
  have hcHJ : (7 : ℝ) / (4 * 3) < c * (J - H) := by linarith only [hcGK, hcGH, hcJK, hsum]
  have hcx : 7 * x < 3 * c := speed_ratio_from_interval (sub_pos.mpr hHJ)
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 7) hcHJ hxHJ
  exact ⟨hcHclear, hcx⟩

/-- Single-active speed separation when `f` is active at `K`. Uses ONLY `f`'s
actual opening at `E`, the raw-prefix ratios `3 * c < b` and `7 * f < 3 * c`,
and `InWay f K`; does NOT assume `InWay c K` or `¬InWay c K`. Transitivity
with `7 * f < 3 * c` then yields `5 * x < c`. -/
theorem actual_history_f_active_K_separates_x
    {b c f x D E F G H J K : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c)
    (hwfD : InWay f D) (hE : E = nextOpening f D)
    (hwBE : InWay b E) (hF : F = nextOpening b E)
    (hwCF : InWay c F) (hG : G = nextOpening c F)
    (hwBG : InWay b G) (hH : H = nextOpening b G)
    (hwxH : InWay x H) (hJ : J = nextOpening x H)
    (hwBJ : InWay b J) (hK : K = nextOpening b J)
    (hfK : InWay f K) :
    ¬InWay f H ∧ 15 * x < 7 * f ∧ 5 * x < c := by
  obtain ⟨Nf, hfE, _, _⟩ := own_opening_phase hf hwfD hE
  obtain ⟨_, _, hEF, hbEF⟩ := own_opening_phase hb hwBE hF
  obtain ⟨_, _, hFG, hcFG⟩ := own_opening_phase hc hwCF hG
  obtain ⟨_, _, hGH, hbGH⟩ := own_opening_phase hb hwBG hH
  obtain ⟨_, _, hHJ, hxHJ⟩ := own_opening_phase hx hwxH hJ
  obtain ⟨_, _, hJK, hbJK⟩ := own_opening_phase hb hwBJ hK
  have hfb : 7 * f < 1 * b := by linarith only [hfc, hcb]
  have hfEF : f * (F - E) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hEF (by norm_num) (by norm_num) hfb hbEF
    norm_num at h
    exact h
  have hfFG : f * (G - F) < 3 / 28 := by
    have h := scaled_gap_mul (a := f) (b := c) (p := 3) (q := 7)
      hFG (by norm_num) (by norm_num) hfc hcFG
    norm_num at h
    exact h
  have hfGH : f * (H - G) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hGH (by norm_num) (by norm_num) hfb hbGH
    norm_num at h
    exact h
  have hfJK : f * (K - J) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hJK (by norm_num) (by norm_num) hfb hbJK
    norm_num at h
    exact h
  have hEH : E < H := lt_trans hEF (lt_trans hFG hGH)
  have hsumEH : f * (H - E) = f * (F - E) + f * (G - F) + f * (H - G) := by ring
  have hfEH : f * (H - E) < 5 / 28 := by linarith only [hsumEH, hfEF, hfFG, hfGH]
  have hfHclear : ¬InWay f H := clear_after_own_exit hf hEH hfE (by linarith only [hfEH])
  have hfEK : 3 / 4 < f * (K - E) :=
    own_opening_return hf (lt_trans hEH (lt_trans hHJ hJK)) hfE hfK
  have hsumEK : f * (K - E) = f * (H - E) + f * (J - H) + f * (K - J) := by ring
  have hfHJ : (15 : ℝ) / (4 * 7) < f * (J - H) := by linarith only [hfEK, hfEH, hfJK, hsumEK]
  have hxf : 15 * x < 7 * f := speed_ratio_from_interval (sub_pos.mpr hHJ)
    (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < 15) hfHJ hxHJ
  have hxc : 5 * x < c := by linarith only [hxf, hfc]
  exact ⟨hfHclear, hxf, hxc⟩

/-- If `f` was clear at `K` and freshly enters at `M = nextOpening c K`, the
actual `E → F → G → H → J → K → M` history forces `12 * x < 7 * f`. -/
theorem actual_history_f_fresh_at_M_separates_x
    {b c f x D E F G H J K M : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c)
    (hwfD : InWay f D) (hE : E = nextOpening f D)
    (hwBE : InWay b E) (hF : F = nextOpening b E)
    (hwCF : InWay c F) (hG : G = nextOpening c F)
    (hwBG : InWay b G) (hH : H = nextOpening b G)
    (hwxH : InWay x H) (hJ : J = nextOpening x H)
    (hwBJ : InWay b J) (hK : K = nextOpening b J)
    (hwcK : InWay c K) (hM : M = nextOpening c K)
    (hfM : InWay f M) :
    12 * x < 7 * f := by
  obtain ⟨Nf, hfE, _, _⟩ := own_opening_phase hf hwfD hE
  obtain ⟨_, _, hEF, hbEF⟩ := own_opening_phase hb hwBE hF
  obtain ⟨_, _, hFG, hcFG⟩ := own_opening_phase hc hwCF hG
  obtain ⟨_, _, hGH, hbGH⟩ := own_opening_phase hb hwBG hH
  obtain ⟨_, _, hHJ, hxHJ⟩ := own_opening_phase hx hwxH hJ
  obtain ⟨_, _, hJK, hbJK⟩ := own_opening_phase hb hwBJ hK
  obtain ⟨_, _, hKM, hcKM⟩ := own_opening_phase hc hwcK hM
  have hfb : 7 * f < 1 * b := by linarith only [hfc, hcb]
  have hfEF : f * (F - E) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hEF (by norm_num) (by norm_num) hfb hbEF
    norm_num at h
    exact h
  have hfFG : f * (G - F) < 3 / 28 := by
    have h := scaled_gap_mul (a := f) (b := c) (p := 3) (q := 7)
      hFG (by norm_num) (by norm_num) hfc hcFG
    norm_num at h
    exact h
  have hfGH : f * (H - G) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hGH (by norm_num) (by norm_num) hfb hbGH
    norm_num at h
    exact h
  have hfJK : f * (K - J) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hJK (by norm_num) (by norm_num) hfb hbJK
    norm_num at h
    exact h
  have hfKM : f * (M - K) < 3 / 28 := by
    have h := scaled_gap_mul (a := f) (b := c) (p := 3) (q := 7)
      hKM (by norm_num) (by norm_num) hfc hcKM
    norm_num at h
    exact h
  have hEH : E < H := lt_trans hEF (lt_trans hFG hGH)
  have hfEM : 3 / 4 < f * (M - E) :=
    own_opening_return hf (lt_trans hEH (lt_trans hHJ (lt_trans hJK hKM))) hfE hfM
  have hsum : f * (M - E) =
      f * (F - E) + f * (G - F) + f * (H - G) + f * (J - H) + f * (K - J) + f * (M - K) := by
    ring
  have hfHJ : (12 : ℝ) / (4 * 7) < f * (J - H) := by
    linarith only [hfEM, hfEF, hfFG, hfGH, hfJK, hfKM, hsum]
  exact speed_ratio_from_interval (sub_pos.mpr hHJ)
    (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < 12) hfHJ hxHJ

/-- If `f` freshly enters at `N = nextOpening b M` after `K → M(c) → N(b)`,
the actual `E → … → N` history forces `11 * x < 7 * f`. -/
theorem actual_history_f_fresh_at_N_separates_x
    {b c f x D E F G H J K M N : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c)
    (hwfD : InWay f D) (hE : E = nextOpening f D)
    (hwBE : InWay b E) (hF : F = nextOpening b E)
    (hwCF : InWay c F) (hG : G = nextOpening c F)
    (hwBG : InWay b G) (hH : H = nextOpening b G)
    (hwxH : InWay x H) (hJ : J = nextOpening x H)
    (hwBJ : InWay b J) (hK : K = nextOpening b J)
    (hwcK : InWay c K) (hM : M = nextOpening c K)
    (hwbM : InWay b M) (hN : N = nextOpening b M)
    (hfN : InWay f N) :
    11 * x < 7 * f := by
  obtain ⟨Nf, hfE, _, _⟩ := own_opening_phase hf hwfD hE
  obtain ⟨_, _, hEF, hbEF⟩ := own_opening_phase hb hwBE hF
  obtain ⟨_, _, hFG, hcFG⟩ := own_opening_phase hc hwCF hG
  obtain ⟨_, _, hGH, hbGH⟩ := own_opening_phase hb hwBG hH
  obtain ⟨_, _, hHJ, hxHJ⟩ := own_opening_phase hx hwxH hJ
  obtain ⟨_, _, hJK, hbJK⟩ := own_opening_phase hb hwBJ hK
  obtain ⟨_, _, hKM, hcKM⟩ := own_opening_phase hc hwcK hM
  obtain ⟨_, _, hMN, hbMN⟩ := own_opening_phase hb hwbM hN
  have hfb : 7 * f < 1 * b := by linarith only [hfc, hcb]
  have hfEF : f * (F - E) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hEF (by norm_num) (by norm_num) hfb hbEF
    norm_num at h
    exact h
  have hfFG : f * (G - F) < 3 / 28 := by
    have h := scaled_gap_mul (a := f) (b := c) (p := 3) (q := 7)
      hFG (by norm_num) (by norm_num) hfc hcFG
    norm_num at h
    exact h
  have hfGH : f * (H - G) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hGH (by norm_num) (by norm_num) hfb hbGH
    norm_num at h
    exact h
  have hfJK : f * (K - J) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hJK (by norm_num) (by norm_num) hfb hbJK
    norm_num at h
    exact h
  have hfKM : f * (M - K) < 3 / 28 := by
    have h := scaled_gap_mul (a := f) (b := c) (p := 3) (q := 7)
      hKM (by norm_num) (by norm_num) hfc hcKM
    norm_num at h
    exact h
  have hfMN : f * (N - M) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hMN (by norm_num) (by norm_num) hfb hbMN
    norm_num at h
    exact h
  have hEH : E < H := lt_trans hEF (lt_trans hFG hGH)
  have hfEN : 3 / 4 < f * (N - E) :=
    own_opening_return hf (lt_trans hEH (lt_trans hHJ (lt_trans hJK (lt_trans hKM hMN)))) hfE hfN
  have hsum : f * (N - E) =
      f * (F - E) + f * (G - F) + f * (H - G) + f * (J - H) +
      f * (K - J) + f * (M - K) + f * (N - M) := by
    ring
  have hfHJ : (11 : ℝ) / (4 * 7) < f * (J - H) := by
    linarith only [hfEN, hfEF, hfFG, hfGH, hfJK, hfKM, hfMN, hsum]
  exact speed_ratio_from_interval (sub_pos.mpr hHJ)
    (by norm_num : (0 : ℝ) < 7) (by norm_num : (0 : ℝ) < 11) hfHJ hxHJ

#print axioms own_opening_phase
#print axioms own_opening_return
#print axioms scaled_gap_mul
#print axioms time_gap_of_speed_lb
#print axioms speed_ratio_from_interval
#print axioms clear_after_own_exit
#print axioms one_clear_of_bounds
#print axioms actual_max_opening
#print axioms step_or_lonely
#print axioms actual_step_at_no_first_clear
#print axioms actual_history_c_active_K_separates_x
#print axioms actual_history_f_active_K_separates_x
#print axioms actual_history_f_fresh_at_M_separates_x
#print axioms actual_history_f_fresh_at_N_separates_x
end N8Review.ZCodeTailKOneActiveDec4CoreV2
