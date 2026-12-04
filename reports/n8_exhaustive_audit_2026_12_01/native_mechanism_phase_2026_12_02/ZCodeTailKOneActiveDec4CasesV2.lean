import ZCodeTailKOneActiveDec4CoreV2
import TailKFreshReaderRollingDec3V8
import TailReturningBRollingDec3V4
import TailThirdHandoverV2

set_option maxHeartbeats 800000

/-! V2 successor to `ZCodeTailKOneActiveDec4CasesV1` (V1 preserved unchanged).
Uses `ZCodeTailKOneActiveDec4CoreV2` and explicitly binds `(a := ...) (b := ...)`
plus pre-typed ratio hypotheses at every `scaled_gap_mul` and
`speed_ratio_from_interval` call to prevent unconstrained metavariables.
Mathematics and theorem statements are preserved verbatim. -/
namespace N8Review.ZCodeTailKOneActiveDec4CasesV2
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailReturningBRollingDec3V4
open N8Review.TailKFreshReaderRollingDec3V8
open N8Review.ZCodeTailKOneActiveDec4CoreV2

/-- A genuine outsider selected at an actual opening `P ∈ (1 / 8, 7 / 8)`. -/
def GenuineOutsiderAt (ds : Finset ℝ) (b c f x P q : ℝ) : Prop :=
  1 / 8 < P ∧ P < 7 / 8 ∧
  q ∈ ds ∧ InWay q P ∧ IsMove ds P (nextOpening q P) ∧
  q ≠ 1 ∧ q ≠ b ∧ q ≠ c ∧ q ≠ f ∧ q ≠ x

/-- Exact short left-edge sliver when a reader clear at `U` freshly enters at `V`. -/
def FreshEntryFace (s U V : ℝ) : Prop :=
  ∃ n : ℤ, (n : ℝ) - 1 / 8 - s * (V - U) < s * U ∧
    s * U ≤ (n : ℝ) - 1 / 8 ∧ |s * V - (n : ℝ)| < 1 / 8

/-- Exhaustive actual-move outcome tree in the `f`-only-active `K` branch.
Every leaf reaches `GenuineOutsiderAt`. -/
def FOnlyKOutcome (ds : Finset ℝ) (b c f x K r : ℝ) : Prop :=
  GenuineOutsiderAt ds b c f x K r ∨
  (r = f ∧ ∃ L : ℝ, L = nextOpening f K ∧ K < L ∧ 1 / 8 < L ∧ L < 74 / 95 ∧
    ¬InWay f L ∧ ¬InWay x L ∧ ¬InWay 1 L ∧
    ((∃ q : ℝ, GenuineOutsiderAt ds b c f x L q) ∨
     (∃ M : ℝ, M = nextOpening c L ∧ L < M ∧ InWay c L ∧ IsMove ds L M ∧
        1 / 8 < M ∧ M < 311 / 380 ∧
        ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
        ((∃ s : ℝ, GenuineOutsiderAt ds b c f x M s) ∨
         (∃ N t : ℝ, N = nextOpening b M ∧ M < N ∧ InWay b M ∧ IsMove ds M N ∧
            1 / 8 < N ∧ N < 79 / 95 ∧
            ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
            GenuineOutsiderAt ds b c f x N t))) ∨
     (∃ N : ℝ, N = nextOpening b L ∧ L < N ∧ InWay b L ∧ IsMove ds L N ∧
        1 / 8 < N ∧ N < 301 / 380 ∧
        ¬InWay b N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
        (InWay c L → ¬InWay c N) ∧
        ((∃ s : ℝ, GenuineOutsiderAt ds b c f x N s) ∨
         (¬InWay c L ∧ InWay c N ∧ FreshEntryFace c L N ∧
          ∃ M2 : ℝ, M2 = nextOpening c N ∧ N < M2 ∧ IsMove ds N M2 ∧
            1 / 8 < M2 ∧ M2 < 79 / 95 ∧
            ¬InWay c M2 ∧ ¬InWay f M2 ∧ ¬InWay x M2 ∧ ¬InWay 1 M2 ∧
            ((∃ t : ℝ, GenuineOutsiderAt ds b c f x M2 t) ∨
             (∃ N2 u : ℝ, N2 = nextOpening b M2 ∧ M2 < N2 ∧
                InWay b M2 ∧ IsMove ds M2 N2 ∧
                1 / 8 < N2 ∧ N2 < 321 / 380 ∧
                ¬InWay b N2 ∧ ¬InWay c N2 ∧ ¬InWay f N2 ∧ ¬InWay x N2 ∧ ¬InWay 1 N2 ∧
                GenuineOutsiderAt ds b c f x N2 u)))))))

/-- Every branch of `FOnlyKOutcome` yields an explicit genuine outsider at some
actual opening `P ≥ K` inside `(1 / 8, 7 / 8)`. -/
theorem f_only_K_outcome_yields_outsider {ds : Finset ℝ} {b c f x K r : ℝ}
    (h : FOnlyKOutcome ds b c f x K r) :
    ∃ P u : ℝ, K ≤ P ∧ GenuineOutsiderAt ds b c f x P u := by
  rcases h with hK | ⟨_, L, _, hKL, _, _, _, _, _, hL⟩
  · exact ⟨K, r, le_rfl, hK⟩
  · rcases hL with ⟨q, hq⟩ | ⟨M, _, hLM, _, _, _, _, _, _, _, _, hM⟩ |
        ⟨N, _, hLN, _, _, _, _, _, _, _, _, _, hN⟩
    · exact ⟨L, q, hKL.le, hq⟩
    · rcases hM with ⟨s, hs⟩ | ⟨N, t, _, hMN, _, _, _, _, _, _, _, _, _, ht⟩
      · exact ⟨M, s, (lt_trans hKL hLM).le, hs⟩
      · exact ⟨N, t, (lt_trans hKL (lt_trans hLM hMN)).le, ht⟩
    · rcases hN with ⟨s, hs⟩ | ⟨_, _, _, M2, _, hNM2, _, _, _, _, _, _, _, hM2⟩
      · exact ⟨N, s, (lt_trans hKL hLN).le, hs⟩
      · rcases hM2 with ⟨t, ht⟩ | ⟨N2, u, _, hM2N2, _, _, _, _, _, _, _, _, _, hu⟩
        · exact ⟨M2, t, (lt_trans hKL (lt_trans hLN hNM2)).le, ht⟩
        · exact ⟨N2, u, (lt_trans hKL (lt_trans hLN (lt_trans hNM2 hM2N2))).le, hu⟩

/-- Helper for the `q = c` step after `L = nextOpening f K` (used both at `L → M`
and at `N → M2`). Clears `c, f, x, 1` at `M` and, if `b` is selected at `M`,
clears all five `{1, b, c, f, x}` at `N = nextOpening b M`. -/
theorem f_only_c_then_b_step
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    {b c f x J L U M : ℝ} {Nf Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hxc : 5 * x < c)
    (hJL : J < L) (hLU : L ≤ U)
    (hfL : f * L = (Nf : ℝ) + 1 / 8) (hxJ : x * J = (Nx : ℝ) + 1 / 8)
    (hfLU : f * (U - L) < 1 / 28) (hxJU : x * (U - J) < 17 / 60)
    (hUlo : 1 / 8 < U) (hUhi : U < 301 / 380)
    (hwcU : InWay c U) (hM : M = nextOpening c U) :
    U < M ∧ 1 / 8 < M ∧ M < U + 3 / 76 ∧
      ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
      ((∃ s : ℝ, GenuineOutsiderAt ds b c f x M s) ∨
       (∃ N t : ℝ, N = nextOpening b M ∧ M < N ∧ InWay b M ∧ IsMove ds M N ∧
          1 / 8 < N ∧ N < M + 1 / 76 ∧
          ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
          GenuineOutsiderAt ds b c f x N t)) := by
  obtain ⟨Nc, hcM, hUM, hcUM⟩ := own_opening_phase hc hwcU hM
  have hUMtime : M - U < 3 / 76 := by
    have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19 / 3) hUM hc19 hcUM
    norm_num at h
    exact h
  have hMlo : 1 / 8 < M := lt_trans hUlo hUM
  have hMhiU : M < U + 3 / 76 := by linarith only [hUMtime]
  have hMhi : M < 7 / 8 := by linarith only [hUhi, hMhiU]
  have hcb1 : 3 * c < 1 * b := by linarith only [hcb]
  have hfb1 : 7 * f < 1 * b := by linarith only [hfc, hcb]
  have hxb1 : 3 * x < 1 * b := by linarith only [hxb]
  have hxc1 : 5 * x < 1 * c := by linarith only [hxc]
  have hfUM : f * (M - U) < 3 / 28 := by
    have h := scaled_gap_mul (a := f) (b := c) (p := 3) (q := 7)
      hUM (by norm_num) (by norm_num) hfc hcUM
    norm_num at h
    exact h
  have hxUM : x * (M - U) < 1 / 20 := by
    have h := scaled_gap_mul (a := x) (b := c) (p := 1) (q := 5)
      hUM (by norm_num) (by norm_num) hxc1 hcUM
    norm_num at h
    exact h
  have hLM : L < M := lt_of_le_of_lt hLU hUM
  have hJM : J < M := lt_trans hJL hLM
  have hfLM : f * (M - L) < 1 / 7 := by
    have hsum : f * (M - L) = f * (U - L) + f * (M - U) := by ring
    linarith only [hsum, hfLU, hfUM]
  have hxJM : x * (M - J) < 1 / 3 := by
    have hsum : x * (M - J) = x * (U - J) + x * (M - U) := by ring
    linarith only [hsum, hxJU, hxUM]
  have hcMclear : ¬InWay c M := by rw [hM]; exact not_inWay_at_nextOpening hc
  have hfMclear : ¬InWay f M := clear_after_own_exit hf hLM hfL (by linarith only [hfLM])
  have hxMclear : ¬InWay x M := clear_after_own_exit hx hJM hxJ (by linarith only [hxJM])
  have h1Mclear : ¬InWay 1 M := one_clear_of_bounds hMlo hMhi
  obtain ⟨s, hs, hws, hms⟩ := actual_step_at_no_first_clear hno hMlo hMhi
  have hs1 : s ≠ 1 := by intro he; subst s; exact h1Mclear hws
  have hsc : s ≠ c := by intro he; subst s; exact hcMclear hws
  have hsf : s ≠ f := by intro he; subst s; exact hfMclear hws
  have hsx : s ≠ x := by intro he; subst s; exact hxMclear hws
  refine ⟨hUM, hMlo, hMhiU, hcMclear, hfMclear, hxMclear, h1Mclear, ?_⟩
  by_cases hsb : s = b
  · subst s
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = nextOpening b M := ⟨nextOpening b M, rfl⟩
    have hmMN : IsMove ds M N := by simpa only [← hN] using hms
    obtain ⟨_, _, hMN, hbMN⟩ := own_opening_phase hb hws hN
    have hMNtime : N - M < 1 / 76 := by
      have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19) hMN hb19 hbMN
      norm_num at h
      exact h
    have hNlo : 1 / 8 < N := lt_trans hMlo hMN
    have hNhiM : N < M + 1 / 76 := by linarith only [hMNtime]
    have hNhi : N < 7 / 8 := by linarith only [hUhi, hMhiU, hNhiM]
    have hcMN : c * (N - M) < 1 / 12 := by
      have h := scaled_gap_mul (a := c) (b := b) (p := 1) (q := 3)
        hMN (by norm_num) (by norm_num) hcb1 hbMN
      norm_num at h
      exact h
    have hfMN : f * (N - M) < 1 / 28 := by
      have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
        hMN (by norm_num) (by norm_num) hfb1 hbMN
      norm_num at h
      exact h
    have hxMN : x * (N - M) < 1 / 12 := by
      have h := scaled_gap_mul (a := x) (b := b) (p := 1) (q := 3)
        hMN (by norm_num) (by norm_num) hxb1 hbMN
      norm_num at h
      exact h
    have hbNclear : ¬InWay b N := by rw [hN]; exact not_inWay_at_nextOpening hb
    have hcNclear : ¬InWay c N := clear_after_own_exit hc hMN hcM (by linarith only [hcMN])
    have hfLN : f * (N - L) < 5 / 28 := by
      have hsum : f * (N - L) = f * (M - L) + f * (N - M) := by ring
      linarith only [hsum, hfLM, hfMN]
    have hfNclear : ¬InWay f N := clear_after_own_exit hf (lt_trans hLM hMN) hfL (by linarith only [hfLN])
    have hxJN : x * (N - J) < 5 / 12 := by
      have hsum : x * (N - J) = x * (M - J) + x * (N - M) := by ring
      linarith only [hsum, hxJM, hxMN]
    have hxNclear : ¬InWay x N := clear_after_own_exit hx (lt_trans hJM hMN) hxJ (by linarith only [hxJN])
    have h1Nclear : ¬InWay 1 N := one_clear_of_bounds hNlo hNhi
    obtain ⟨t, ht, hwt, hmt⟩ := actual_step_at_no_first_clear hno hNlo hNhi
    have ht1 : t ≠ 1 := by intro he; subst t; exact h1Nclear hwt
    have htb : t ≠ b := by intro he; subst t; exact hbNclear hwt
    have htc : t ≠ c := by intro he; subst t; exact hcNclear hwt
    have htf : t ≠ f := by intro he; subst t; exact hfNclear hwt
    have htx : t ≠ x := by intro he; subst t; exact hxNclear hwt
    exact Or.inr ⟨N, t, hN, hMN, hws, hmMN, hNlo, hNhiM,
      hbNclear, hcNclear, hfNclear, hxNclear, h1Nclear,
      ⟨hNlo, hNhi, ht, hwt, hmt, ht1, htb, htc, htf, htx⟩⟩
  · exact Or.inl ⟨s, hMlo, hMhi, hs, hws, hms, hs1, hsb, hsc, hsf, hsx⟩

/-- Complete resolution of the `f`-only-active `K` branch (`¬InWay c K ∧ InWay f K`):
retains the active-only weak maximum comparison `nextOpening f K ≤ nextOpening r K`
and forces `FOnlyKOutcome` (every leaf is a genuine outsider outside `{1, b, c, f, x}`). -/
theorem f_only_active_K_forces_outsider
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ u : ℝ, u ∈ ds → (1 : ℝ) ≤ u)
    {b c f x H J K r : ℝ}
    (hbmem : b ∈ ds) (hcmem : c ∈ ds) (hfmem : f ∈ ds) (hxmem : x ∈ ds)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b)
    (hxf : 15 * x < 7 * f) (hxc : 5 * x < c)
    (hHlo : 1 / 8 < H) (hHhi : H < 91 / 228)
    (hwxH : InWay x H) (hJ : J = nextOpening x H)
    (hwBJ : InWay b J) (hK : K = nextOpening b J)
    (hbclearK : ¬InWay b K) (hxclearK : ¬InWay x K) (h1clearK : ¬InWay 1 K)
    (hcclearK : ¬InWay c K) (hfK : InWay f K)
    (hr : r ∈ ds) (hwr : InWay r K) (hmK : IsMove ds K (nextOpening r K)) :
    nextOpening f K ≤ nextOpening r K ∧ FOnlyKOutcome ds b c f x K r := by
  have hb : 0 < b := by linarith only [hmin b hbmem]
  have hc : 0 < c := by linarith only [hmin c hcmem]
  have hf : 0 < f := by linarith only [hmin f hfmem]
  have hx : 0 < x := by linarith only [hmin x hxmem]
  have hxlower : 1 ≤ x := hmin x hxmem
  have hKbounds := actual_HJK_endpoint_bound hb19 hxlower hHlo hHhi hwxH hJ hwBJ hK
  have hmaxF : nextOpening f K ≤ nextOpening r K := actual_max_opening hmK hfmem hfK
  refine ⟨hmaxF, ?_⟩
  by_cases hrf : r = f
  · subst r
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = nextOpening f K := ⟨nextOpening f K, rfl⟩
    obtain ⟨Nx, hxJ, _, _⟩ := own_opening_phase hx hwxH hJ
    obtain ⟨_, _, hJK, hbJK⟩ := own_opening_phase hb hwBJ hK
    obtain ⟨Nf, hfL, hKL, hfKL⟩ := own_opening_phase hf hfK hL
    have hfLower : 15 / 7 < f := by linarith only [hxf, hxlower]
    have hKLtime : L - K < 7 / 60 := by
      have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 15 / 7) hKL hfLower hfKL
      norm_num at h
      exact h
    have hLlo : 1 / 8 < L := lt_trans hKbounds.1 hKL
    have hLhi : L < 74 / 95 := by linarith only [hKbounds.2, hKLtime]
    have hLhi78 : L < 7 / 8 := by linarith only [hLhi]
    have hcb1 : 3 * c < 1 * b := by linarith only [hcb]
    have hfb1 : 7 * f < 1 * b := by linarith only [hfc, hcb]
    have hxb1 : 3 * x < 1 * b := by linarith only [hxb]
    have hxJK : x * (K - J) < 1 / 12 := by
      have h := scaled_gap_mul (a := x) (b := b) (p := 1) (q := 3)
        hJK (by norm_num) (by norm_num) hxb1 hbJK
      norm_num at h
      exact h
    have hxKL : x * (L - K) < 7 / 60 := by
      have h := scaled_gap_mul (a := x) (b := f) (p := 7) (q := 15)
        hKL (by norm_num) (by norm_num) hxf hfKL
      norm_num at h
      exact h
    have hJL : J < L := lt_trans hJK hKL
    have hxJL : x * (L - J) < 1 / 5 := by
      have hsum : x * (L - J) = x * (K - J) + x * (L - K) := by ring
      linarith only [hsum, hxJK, hxKL]
    have hfLclear : ¬InWay f L := by rw [hL]; exact not_inWay_at_nextOpening hf
    have hxLclear : ¬InWay x L := clear_after_own_exit hx hJL hxJ (by linarith only [hxJL])
    have h1Lclear : ¬InWay 1 L := one_clear_of_bounds hLlo hLhi78
    obtain ⟨q, hq, hwq, hmq⟩ := actual_step_at_no_first_clear hno hLlo hLhi78
    have hq1 : q ≠ 1 := by intro he; subst q; exact h1Lclear hwq
    have hqf : q ≠ f := by intro he; subst q; exact hfLclear hwq
    have hqx : q ≠ x := by intro he; subst q; exact hxLclear hwq
    refine Or.inr ⟨rfl, L, hL, hKL, hLlo, hLhi, hfLclear, hxLclear, h1Lclear, ?_⟩
    by_cases hqc : q = c
    · subst q
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = nextOpening c L := ⟨nextOpening c L, rfl⟩
      have hmLM : IsMove ds L M := by simpa only [← hM] using hmq
      have hstep := f_only_c_then_b_step hno hb hc hf hx hb19 hc19 hcb hfc hxb hxc
        hJL le_rfl hfL hxJ (by rw [sub_self, mul_zero]; norm_num) (by linarith only [hxJL])
        hLlo (by linarith only [hLhi]) hwq hM
      rcases hstep with ⟨hLM, hMlo, hMhiL, hcMclear, hfMclear, hxMclear, h1Mclear, hMcont⟩
      have hMhi : M < 311 / 380 := by linarith only [hLhi, hMhiL]
      refine Or.inr (Or.inl ⟨M, hM, hLM, hwq, hmLM, hMlo, hMhi,
        hcMclear, hfMclear, hxMclear, h1Mclear, ?_⟩)
      rcases hMcont with hMs | ⟨N, t, hN, hMN, hwbM, hmMN, hNlo, hNhiM,
          hbN, hcN, hfN, hxN, h1N, ht⟩
      · exact Or.inl hMs
      · exact Or.inr ⟨N, t, hN, hMN, hwbM, hmMN, hNlo, by linarith only [hMhi, hNhiM],
          hbN, hcN, hfN, hxN, h1N, ht⟩
    · by_cases hqb : q = b
      · subst q
        obtain ⟨N, hN⟩ : ∃ N : ℝ, N = nextOpening b L := ⟨nextOpening b L, rfl⟩
        have hmLN : IsMove ds L N := by simpa only [← hN] using hmq
        obtain ⟨_, _, hLN, hbLN⟩ := own_opening_phase hb hwq hN
        have hLNtime : N - L < 1 / 76 := by
          have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19) hLN hb19 hbLN
          norm_num at h
          exact h
        have hNlo : 1 / 8 < N := lt_trans hLlo hLN
        have hNhi : N < 301 / 380 := by linarith only [hLhi, hLNtime]
        have hNhi78 : N < 7 / 8 := by linarith only [hNhi]
        have hcLN : c * (N - L) < 1 / 12 := by
          have h := scaled_gap_mul (a := c) (b := b) (p := 1) (q := 3)
            hLN (by norm_num) (by norm_num) hcb1 hbLN
          norm_num at h
          exact h
        have hfLN : f * (N - L) < 1 / 28 := by
          have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
            hLN (by norm_num) (by norm_num) hfb1 hbLN
          norm_num at h
          exact h
        have hxLN : x * (N - L) < 1 / 12 := by
          have h := scaled_gap_mul (a := x) (b := b) (p := 1) (q := 3)
            hLN (by norm_num) (by norm_num) hxb1 hbLN
          norm_num at h
          exact h
        have hxJN : x * (N - J) < 17 / 60 := by
          have hsum : x * (N - J) = x * (L - J) + x * (N - L) := by ring
          linarith only [hsum, hxJL, hxLN]
        have hbNclear : ¬InWay b N := by rw [hN]; exact not_inWay_at_nextOpening hb
        have hfNclear : ¬InWay f N := clear_after_own_exit hf hLN hfL (by linarith only [hfLN])
        have hxNclear : ¬InWay x N := clear_after_own_exit hx (lt_trans hJL hLN) hxJ (by linarith only [hxJN])
        have h1Nclear : ¬InWay 1 N := one_clear_of_bounds hNlo hNhi78
        have hcExcl : InWay c L → ¬InWay c N := by
          intro hwcL
          exact active_reader_at_J_clears_at_K hb hc hcmem (by linarith only [hcb, hb])
            hwq hwcL hmLN hN
        obtain ⟨s, hs, hws, hms⟩ := actual_step_at_no_first_clear hno hNlo hNhi78
        have hs1 : s ≠ 1 := by intro he; subst s; exact h1Nclear hws
        have hsb : s ≠ b := by intro he; subst s; exact hbNclear hws
        have hsf : s ≠ f := by intro he; subst s; exact hfNclear hws
        have hsx : s ≠ x := by intro he; subst s; exact hxNclear hws
        refine Or.inr (Or.inr ⟨N, hN, hLN, hwq, hmLN, hNlo, hNhi,
          hbNclear, hfNclear, hxNclear, h1Nclear, hcExcl, ?_⟩)
        by_cases hsc : s = c
        · subst s
          have hcLclear : ¬InWay c L := fun hwcL => hcExcl hwcL hws
          have hfaceC : FreshEntryFace c L N :=
            clear_reader_fresh_face hc hLN (by linarith only [hcLN]) hcLclear hws
          obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, M2 = nextOpening c N := ⟨nextOpening c N, rfl⟩
          have hmNM2 : IsMove ds N M2 := by simpa only [← hM2] using hms
          have hstep2 := f_only_c_then_b_step hno hb hc hf hx hb19 hc19 hcb hfc hxb hxc
            hJL hLN.le hfL hxJ hfLN hxJN hNlo hNhi hws hM2
          rcases hstep2 with ⟨hNM2, hM2lo, hM2hiN, hcM2, hfM2, hxM2, h1M2, hM2cont⟩
          have hM2hi : M2 < 79 / 95 := by linarith only [hNhi, hM2hiN]
          refine Or.inr ⟨hcLclear, hws, hfaceC, M2, hM2, hNM2, hmNM2, hM2lo, hM2hi,
            hcM2, hfM2, hxM2, h1M2, ?_⟩
          rcases hM2cont with hM2t | ⟨N2, u, hN2, hM2N2, hwbM2, hmM2N2, hN2lo, hN2hiM2,
              hbN2, hcN2, hfN2, hxN2, h1N2, hu⟩
          · exact Or.inl hM2t
          · exact Or.inr ⟨N2, u, hN2, hM2N2, hwbM2, hmM2N2, hN2lo, by linarith only [hM2hi, hN2hiM2],
              hbN2, hcN2, hfN2, hxN2, h1N2, hu⟩
        · exact Or.inl ⟨s, hNlo, hNhi78, hs, hws, hms, hs1, hsb, hsc, hsf, hsx⟩
      · exact Or.inl ⟨q, hLlo, hLhi78, hq, hwq, hmq, hq1, hqb, hqc, hqf, hqx⟩
  · have hr1 : r ≠ 1 := by intro he; subst r; exact h1clearK hwr
    have hrb : r ≠ b := by intro he; subst r; exact hbclearK hwr
    have hrc : r ≠ c := by intro he; subst r; exact hcclearK hwr
    have hrx : r ≠ x := by intro he; subst r; exact hxclearK hwr
    exact Or.inl ⟨hKbounds.1, by linarith only [hKbounds.2], hr, hwr, hmK, hr1, hrb, hrc, hrf, hrx⟩

/-- Exhaustive actual-move outcome tree in the `c`-only-active `K` branch
(`InWay c K ∧ ¬InWay f K`). Every branch either reaches `GenuineOutsiderAt`
or lands on one of three explicit fresh-`f`-selected faces with derived speed
separations (`12 * x < 7 * f` or `11 * x < 7 * f`) and returning-`c` faces
(`3 * f < c` or `8 * f < 3 * c`). -/
def COnlyKOutcome (ds : Finset ℝ) (b c f x K r : ℝ) : Prop :=
  GenuineOutsiderAt ds b c f x K r ∨
  (r = c ∧ ∃ M : ℝ, M = nextOpening c K ∧ K < M ∧ 1 / 8 < M ∧ M < 40 / 57 ∧
    ¬InWay c M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
    (¬InWay f M ∨ (FreshEntryFace f K M ∧ 12 * x < 7 * f)) ∧
    ((∃ q : ℝ, GenuineOutsiderAt ds b c f x M q) ∨
     (∃ N : ℝ, N = nextOpening b M ∧ M < N ∧ InWay b M ∧ IsMove ds M N ∧
        1 / 8 < N ∧ N < 163 / 228 ∧
        ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
        (InWay f M → ¬InWay f N) ∧
        ((∃ s : ℝ, GenuineOutsiderAt ds b c f x N s) ∨
         (¬InWay f M ∧ InWay f N ∧ FreshEntryFace f M N ∧ 11 * x < 7 * f ∧
          ∃ P' t : ℝ, P' = nextOpening f N ∧ N < P' ∧ IsMove ds N P' ∧
            1 / 8 < P' ∧ P' < 548 / 627 ∧
            ¬InWay f P' ∧ ¬InWay x P' ∧ ¬InWay 1 P' ∧
            (¬InWay c P' ∨ 8 * f < 3 * c) ∧
            t ∈ ds ∧ InWay t P' ∧ IsMove ds P' (nextOpening t P') ∧
            (GenuineOutsiderAt ds b c f x P' t ∨ t = b ∨ (t = c ∧ 8 * f < 3 * c))))) ∨
     (InWay f M ∧ FreshEntryFace f K M ∧ 12 * x < 7 * f ∧
      ∃ P : ℝ, P = nextOpening f M ∧ M < P ∧ IsMove ds M P ∧
        1 / 8 < P ∧ P < 773 / 912 ∧
        ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay 1 P ∧
        (¬InWay c P ∨ 3 * f < c) ∧
        ((∃ s : ℝ, GenuineOutsiderAt ds b c f x P s) ∨
         (InWay c P ∧ IsMove ds P (nextOpening c P) ∧ 3 * f < c) ∨
         (∃ N' : ℝ, N' = nextOpening b P ∧ P < N' ∧ InWay b P ∧ IsMove ds P N' ∧
            1 / 8 < N' ∧ N' < 785 / 912 ∧
            ¬InWay b N' ∧ ¬InWay f N' ∧ ¬InWay x N' ∧ ¬InWay 1 N' ∧
            (InWay c P → ¬InWay c N') ∧
            ((∃ t : ℝ, GenuineOutsiderAt ds b c f x N' t) ∨
             (¬InWay c P ∧ InWay c N' ∧ FreshEntryFace c P N' ∧ 8 * f < 3 * c ∧
              IsMove ds N' (nextOpening c N'))))))))

/-- Helper for the `q = f` branch after `M = nextOpening c K` in the
`c`-only-active case. -/
theorem c_only_after_M_f_selected
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    {b c f x J M P : ℝ} {Nc Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hxlower : 1 ≤ x) (hb19 : 19 < b)
    (hcmem : c ∈ ds)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hxfM : 12 * x < 7 * f)
    (hJM : J < M) (hMlo : 1 / 8 < M) (hMhi : M < 40 / 57)
    (hcM : c * M = (Nc : ℝ) + 1 / 8) (hxJ : x * J = (Nx : ℝ) + 1 / 8)
    (hxJM : x * (M - J) < 4 / 21)
    (hwfM : InWay f M) (hP : P = nextOpening f M) :
    M < P ∧ 1 / 8 < P ∧ P < 773 / 912 ∧
      ¬InWay f P ∧ ¬InWay x P ∧ ¬InWay 1 P ∧
      (¬InWay c P ∨ 3 * f < c) ∧
      ((∃ s : ℝ, GenuineOutsiderAt ds b c f x P s) ∨
       (InWay c P ∧ IsMove ds P (nextOpening c P) ∧ 3 * f < c) ∨
       (∃ N' : ℝ, N' = nextOpening b P ∧ P < N' ∧ InWay b P ∧ IsMove ds P N' ∧
          1 / 8 < N' ∧ N' < 785 / 912 ∧
          ¬InWay b N' ∧ ¬InWay f N' ∧ ¬InWay x N' ∧ ¬InWay 1 N' ∧
          (InWay c P → ¬InWay c N') ∧
          ((∃ t : ℝ, GenuineOutsiderAt ds b c f x N' t) ∨
           (¬InWay c P ∧ InWay c N' ∧ FreshEntryFace c P N' ∧ 8 * f < 3 * c ∧
            IsMove ds N' (nextOpening c N'))))) := by
  obtain ⟨Nf, hfP, hMP, hfMP⟩ := own_opening_phase hf hwfM hP
  have hfLower : 12 / 7 < f := by linarith only [hxfM, hxlower]
  have hMPtime : P - M < 7 / 48 := by
    have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 12 / 7) hMP hfLower hfMP
    norm_num at h
    exact h
  have hPlo : 1 / 8 < P := lt_trans hMlo hMP
  have hPhi : P < 773 / 912 := by linarith only [hMhi, hMPtime]
  have hPhi78 : P < 7 / 8 := by linarith only [hPhi]
  have hcb1 : 3 * c < 1 * b := by linarith only [hcb]
  have hfb1 : 7 * f < 1 * b := by linarith only [hfc, hcb]
  have hxb1 : 3 * x < 1 * b := by linarith only [hxb]
  have hxMP : x * (P - M) < 7 / 48 := by
    have h := scaled_gap_mul (a := x) (b := f) (p := 7) (q := 12)
      hMP (by norm_num) (by norm_num) hxfM hfMP
    norm_num at h
    exact h
  have hJP : J < P := lt_trans hJM hMP
  have hxJP : x * (P - J) < 113 / 336 := by
    have hsum : x * (P - J) = x * (M - J) + x * (P - M) := by ring
    linarith only [hsum, hxJM, hxMP]
  have hfPclear : ¬InWay f P := by rw [hP]; exact not_inWay_at_nextOpening hf
  have hxPclear : ¬InWay x P := clear_after_own_exit hx hJP hxJ (by linarith only [hxJP])
  have h1Pclear : ¬InWay 1 P := one_clear_of_bounds hPlo hPhi78
  have hcPsplit : ¬InWay c P ∨ 3 * f < c := by
    by_cases hcP : InWay c P
    · have hcMP : 3 / 4 < c * (P - M) := own_opening_return hc hMP hcM hcP
      have hcMP' : (3 : ℝ) / (4 * 1) < c * (P - M) := by linarith only [hcMP]
      have h3fc : 3 * f < 1 * c := speed_ratio_from_interval (sub_pos.mpr hMP)
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3) hcMP' hfMP
      exact Or.inr (by linarith only [h3fc])
    · exact Or.inl hcP
  obtain ⟨s, hs, hws, hms⟩ := actual_step_at_no_first_clear hno hPlo hPhi78
  have hs1 : s ≠ 1 := by intro he; subst s; exact h1Pclear hws
  have hsf : s ≠ f := by intro he; subst s; exact hfPclear hws
  have hsx : s ≠ x := by intro he; subst s; exact hxPclear hws
  refine ⟨hMP, hPlo, hPhi, hfPclear, hxPclear, h1Pclear, hcPsplit, ?_⟩
  by_cases hsc : s = c
  · subst s
    have h3fc : 3 * f < c := by
      rcases hcPsplit with hcl | hfast
      · exact (hcl hws).elim
      · exact hfast
    exact Or.inr (Or.inl ⟨hws, hms, h3fc⟩)
  · by_cases hsb : s = b
    · subst s
      obtain ⟨N', hN'⟩ : ∃ N' : ℝ, N' = nextOpening b P := ⟨nextOpening b P, rfl⟩
      have hmPN' : IsMove ds P N' := by simpa only [← hN'] using hms
      obtain ⟨_, _, hPN', hbPN'⟩ := own_opening_phase hb hws hN'
      have hPN'time : N' - P < 1 / 76 := by
        have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19) hPN' hb19 hbPN'
        norm_num at h
        exact h
      have hN'lo : 1 / 8 < N' := lt_trans hPlo hPN'
      have hN'hi : N' < 785 / 912 := by linarith only [hPhi, hPN'time]
      have hN'hi78 : N' < 7 / 8 := by linarith only [hN'hi]
      have hcPN' : c * (N' - P) < 1 / 12 := by
        have h := scaled_gap_mul (a := c) (b := b) (p := 1) (q := 3)
          hPN' (by norm_num) (by norm_num) hcb1 hbPN'
        norm_num at h
        exact h
      have hfPN' : f * (N' - P) < 1 / 28 := by
        have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
          hPN' (by norm_num) (by norm_num) hfb1 hbPN'
        norm_num at h
        exact h
      have hxPN' : x * (N' - P) < 1 / 12 := by
        have h := scaled_gap_mul (a := x) (b := b) (p := 1) (q := 3)
          hPN' (by norm_num) (by norm_num) hxb1 hbPN'
        norm_num at h
        exact h
      have hxJN' : x * (N' - J) < 141 / 336 := by
        have hsum : x * (N' - J) = x * (P - J) + x * (N' - P) := by ring
        linarith only [hsum, hxJP, hxPN']
      have hbN'clear : ¬InWay b N' := by rw [hN']; exact not_inWay_at_nextOpening hb
      have hfN'clear : ¬InWay f N' := clear_after_own_exit hf hPN' hfP (by linarith only [hfPN'])
      have hxN'clear : ¬InWay x N' :=
        clear_after_own_exit hx (lt_trans hJP hPN') hxJ (by linarith only [hxJN'])
      have h1N'clear : ¬InWay 1 N' := one_clear_of_bounds hN'lo hN'hi78
      have hcExcl : InWay c P → ¬InWay c N' := by
        intro hwcP
        exact active_reader_at_J_clears_at_K hb hc hcmem (by linarith only [hcb, hb])
          hws hwcP hmPN' hN'
      obtain ⟨t, ht, hwt, hmt⟩ := actual_step_at_no_first_clear hno hN'lo hN'hi78
      have ht1 : t ≠ 1 := by intro he; subst t; exact h1N'clear hwt
      have htb : t ≠ b := by intro he; subst t; exact hbN'clear hwt
      have htf : t ≠ f := by intro he; subst t; exact hfN'clear hwt
      have htx : t ≠ x := by intro he; subst t; exact hxN'clear hwt
      refine Or.inr (Or.inr ⟨N', hN', hPN', hws, hmPN', hN'lo, hN'hi,
        hbN'clear, hfN'clear, hxN'clear, h1N'clear, hcExcl, ?_⟩)
      by_cases htc : t = c
      · subst t
        have hcPclear : ¬InWay c P := fun hwcP => hcExcl hwcP hwt
        have hfaceC : FreshEntryFace c P N' :=
          clear_reader_fresh_face hc hPN' (by linarith only [hcPN']) hcPclear hwt
        have hcMN' : 3 / 4 < c * (N' - M) :=
          own_opening_return hc (lt_trans hMP hPN') hcM hwt
        have hsumC : c * (N' - M) = c * (P - M) + c * (N' - P) := by ring
        have hcMP : (8 : ℝ) / (4 * 3) < c * (P - M) := by linarith only [hcMN', hcPN', hsumC]
        have h8f3c : 8 * f < 3 * c := speed_ratio_from_interval (sub_pos.mpr hMP)
          (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 8) hcMP hfMP
        exact Or.inr ⟨hcPclear, hwt, hfaceC, h8f3c, hmt⟩
      · exact Or.inl ⟨t, hN'lo, hN'hi78, ht, hwt, hmt, ht1, htb, htc, htf, htx⟩
    · exact Or.inl ⟨s, hPlo, hPhi78, hs, hws, hms, hs1, hsb, hsc, hsf, hsx⟩

/-- Helper for the `q = b` branch after `M = nextOpening c K` in the
`c`-only-active case. If `InWay f M`, then `f` clears at `N = nextOpening b M`
and an outsider is forced at `N`. If `¬InWay f M`, fresh `f` re-entry at `N`
forces `11 * x < 7 * f` and continues to `P' = nextOpening f N < 548 / 627`. -/
theorem c_only_after_M_b_selected
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    {b c f x D E F G H J K M N : ℝ} {Nc Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hxlower : 1 ≤ x) (hb19 : 19 < b)
    (hfmem : f ∈ ds)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b)
    (hwfD : InWay f D) (hE : E = nextOpening f D)
    (hwBE : InWay b E) (hF : F = nextOpening b E)
    (hwCF : InWay c F) (hG : G = nextOpening c F)
    (hwBG : InWay b G) (hH : H = nextOpening b G)
    (hwxH : InWay x H) (hJ : J = nextOpening x H)
    (hwBJ : InWay b J) (hK : K = nextOpening b J)
    (hwcK : InWay c K) (hM : M = nextOpening c K)
    (hJM : J < M) (hMlo : 1 / 8 < M) (hMhi : M < 40 / 57)
    (hcM : c * M = (Nc : ℝ) + 1 / 8) (hxJ : x * J = (Nx : ℝ) + 1 / 8)
    (hxJM : x * (M - J) < 4 / 21)
    (hwbM : InWay b M) (hN : N = nextOpening b M) (hmMN : IsMove ds M N) :
    M < N ∧ 1 / 8 < N ∧ N < 163 / 228 ∧
      ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
      (InWay f M → ¬InWay f N) ∧
      ((∃ s : ℝ, GenuineOutsiderAt ds b c f x N s) ∨
       (¬InWay f M ∧ InWay f N ∧ FreshEntryFace f M N ∧ 11 * x < 7 * f ∧
        ∃ P' t : ℝ, P' = nextOpening f N ∧ N < P' ∧ IsMove ds N P' ∧
          1 / 8 < P' ∧ P' < 548 / 627 ∧
          ¬InWay f P' ∧ ¬InWay x P' ∧ ¬InWay 1 P' ∧
          (¬InWay c P' ∨ 8 * f < 3 * c) ∧
          t ∈ ds ∧ InWay t P' ∧ IsMove ds P' (nextOpening t P') ∧
          (GenuineOutsiderAt ds b c f x P' t ∨ t = b ∨ (t = c ∧ 8 * f < 3 * c)))) := by
  obtain ⟨_, _, hMN, hbMN⟩ := own_opening_phase hb hwbM hN
  have hMNtime : N - M < 1 / 76 := by
    have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19) hMN hb19 hbMN
    norm_num at h
    exact h
  have hNlo : 1 / 8 < N := lt_trans hMlo hMN
  have hNhi : N < 163 / 228 := by linarith only [hMhi, hMNtime]
  have hNhi78 : N < 7 / 8 := by linarith only [hNhi]
  have hcb1 : 3 * c < 1 * b := by linarith only [hcb]
  have hfb1 : 7 * f < 1 * b := by linarith only [hfc, hcb]
  have hxb1 : 3 * x < 1 * b := by linarith only [hxb]
  have hcMN : c * (N - M) < 1 / 12 := by
    have h := scaled_gap_mul (a := c) (b := b) (p := 1) (q := 3)
      hMN (by norm_num) (by norm_num) hcb1 hbMN
    norm_num at h
    exact h
  have hfMN : f * (N - M) < 1 / 28 := by
    have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
      hMN (by norm_num) (by norm_num) hfb1 hbMN
    norm_num at h
    exact h
  have hxMN : x * (N - M) < 1 / 12 := by
    have h := scaled_gap_mul (a := x) (b := b) (p := 1) (q := 3)
      hMN (by norm_num) (by norm_num) hxb1 hbMN
    norm_num at h
    exact h
  have hJN : J < N := lt_trans hJM hMN
  have hxJN : x * (N - J) < 23 / 84 := by
    have hsum : x * (N - J) = x * (M - J) + x * (N - M) := by ring
    linarith only [hsum, hxJM, hxMN]
  have hbNclear : ¬InWay b N := by rw [hN]; exact not_inWay_at_nextOpening hb
  have hcNclear : ¬InWay c N := clear_after_own_exit hc hMN hcM (by linarith only [hcMN])
  have hxNclear : ¬InWay x N := clear_after_own_exit hx hJN hxJ (by linarith only [hxJN])
  have h1Nclear : ¬InWay 1 N := one_clear_of_bounds hNlo hNhi78
  have hfExcl : InWay f M → ¬InWay f N := by
    intro hwfM
    exact active_reader_at_J_clears_at_K hb hf hfmem (by linarith only [hfc, hcb, hb])
      hwbM hwfM hmMN hN
  obtain ⟨s, hs, hws, hms⟩ := actual_step_at_no_first_clear hno hNlo hNhi78
  have hs1 : s ≠ 1 := by intro he; subst s; exact h1Nclear hws
  have hsb : s ≠ b := by intro he; subst s; exact hbNclear hws
  have hsc : s ≠ c := by intro he; subst s; exact hcNclear hws
  have hsx : s ≠ x := by intro he; subst s; exact hxNclear hws
  refine ⟨hMN, hNlo, hNhi, hbNclear, hcNclear, hxNclear, h1Nclear, hfExcl, ?_⟩
  by_cases hsf : s = f
  · subst s
    have hfMclear : ¬InWay f M := fun hwfM => hfExcl hwfM hws
    have hfaceF : FreshEntryFace f M N :=
      clear_reader_fresh_face hf hMN (by linarith only [hfMN]) hfMclear hws
    have h11 : 11 * x < 7 * f := actual_history_f_fresh_at_N_separates_x
      hb hc hf hx hcb hfc hwfD hE hwBE hF hwCF hG hwBG hH hwxH hJ hwBJ hK
      hwcK hM hwbM hN hws
    obtain ⟨P', hP'⟩ : ∃ P' : ℝ, P' = nextOpening f N := ⟨nextOpening f N, rfl⟩
    have hmNP' : IsMove ds N P' := by simpa only [← hP'] using hms
    obtain ⟨_, _, hNP', hfNP'⟩ := own_opening_phase hf hws hP'
    have hfLower : 11 / 7 < f := by linarith only [h11, hxlower]
    have hNP'time : P' - N < 7 / 44 := by
      have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 11 / 7) hNP' hfLower hfNP'
      norm_num at h
      exact h
    have hP'lo : 1 / 8 < P' := lt_trans hNlo hNP'
    have hP'hi : P' < 548 / 627 := by linarith only [hNhi, hNP'time]
    have hP'hi78 : P' < 7 / 8 := by linarith only [hP'hi]
    have hxNP' : x * (P' - N) < 7 / 44 := by
      have h := scaled_gap_mul (a := x) (b := f) (p := 7) (q := 11)
        hNP' (by norm_num) (by norm_num) h11 hfNP'
      norm_num at h
      exact h
    have hxJP' : x * (P' - J) < 100 / 231 := by
      have hsum : x * (P' - J) = x * (N - J) + x * (P' - N) := by ring
      linarith only [hsum, hxJN, hxNP']
    have hfP'clear : ¬InWay f P' := by rw [hP']; exact not_inWay_at_nextOpening hf
    have hxP'clear : ¬InWay x P' :=
      clear_after_own_exit hx (lt_trans hJN hNP') hxJ (by linarith only [hxJP'])
    have h1P'clear : ¬InWay 1 P' := one_clear_of_bounds hP'lo hP'hi78
    have hcP'split : ¬InWay c P' ∨ 8 * f < 3 * c := by
      by_cases hcP' : InWay c P'
      · have hcMP' : 3 / 4 < c * (P' - M) :=
          own_opening_return hc (lt_trans hMN hNP') hcM hcP'
        have hsumC : c * (P' - M) = c * (N - M) + c * (P' - N) := by ring
        have hcNP' : (8 : ℝ) / (4 * 3) < c * (P' - N) := by linarith only [hcMP', hcMN, hsumC]
        exact Or.inr (speed_ratio_from_interval (sub_pos.mpr hNP')
          (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 8) hcNP' hfNP')
      · exact Or.inl hcP'
    obtain ⟨t, ht, hwt, hmt⟩ := actual_step_at_no_first_clear hno hP'lo hP'hi78
    have ht1 : t ≠ 1 := by intro he; subst t; exact h1P'clear hwt
    have htf : t ≠ f := by intro he; subst t; exact hfP'clear hwt
    have htx : t ≠ x := by intro he; subst t; exact hxP'clear hwt
    refine Or.inr ⟨hfMclear, hws, hfaceF, h11, P', t, hP', hNP', hmNP', hP'lo, hP'hi,
      hfP'clear, hxP'clear, h1P'clear, hcP'split, ht, hwt, hmt, ?_⟩
    by_cases htb : t = b
    · exact Or.inr (Or.inl htb)
    · by_cases htc : t = c
      · subst t
        have h8f3c : 8 * f < 3 * c := by
          rcases hcP'split with hcl | hfast
          · exact (hcl hwt).elim
          · exact hfast
        exact Or.inr (Or.inr ⟨rfl, h8f3c⟩)
      · exact Or.inl ⟨hP'lo, hP'hi78, ht, hwt, hmt, ht1, htb, htc, htf, htx⟩
  · exact Or.inl ⟨s, hNlo, hNhi78, hs, hws, hms, hs1, hsb, hsc, hsf, hsx⟩

/-- Exact forced continuation of the `c`-only-active `K` branch
(`InWay c K ∧ ¬InWay f K`): retains the active-only weak maximum comparison
`nextOpening c K ≤ nextOpening r K` and derives `COnlyKOutcome`. -/
theorem c_only_active_K_continues
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ u : ℝ, u ∈ ds → (1 : ℝ) ≤ u)
    {b c f x D E F G H J K r : ℝ}
    (hbmem : b ∈ ds) (hcmem : c ∈ ds) (hfmem : f ∈ ds) (hxmem : x ∈ ds)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hcx : 7 * x < 3 * c)
    (hHlo : 1 / 8 < H) (hHhi : H < 91 / 228)
    (hwfD : InWay f D) (hE : E = nextOpening f D)
    (hwBE : InWay b E) (hF : F = nextOpening b E)
    (hwCF : InWay c F) (hG : G = nextOpening c F)
    (hwBG : InWay b G) (hH : H = nextOpening b G)
    (hwxH : InWay x H) (hJ : J = nextOpening x H)
    (hwBJ : InWay b J) (hK : K = nextOpening b J)
    (hbclearK : ¬InWay b K) (hxclearK : ¬InWay x K) (h1clearK : ¬InWay 1 K)
    (hcK : InWay c K) (hfclearK : ¬InWay f K)
    (hr : r ∈ ds) (hwr : InWay r K) (hmK : IsMove ds K (nextOpening r K)) :
    nextOpening c K ≤ nextOpening r K ∧ COnlyKOutcome ds b c f x K r := by
  have hb : 0 < b := by linarith only [hmin b hbmem]
  have hc : 0 < c := by linarith only [hmin c hcmem]
  have hf : 0 < f := by linarith only [hmin f hfmem]
  have hx : 0 < x := by linarith only [hmin x hxmem]
  have hxlower : 1 ≤ x := hmin x hxmem
  have hKbounds := actual_HJK_endpoint_bound hb19 hxlower hHlo hHhi hwxH hJ hwBJ hK
  have hmaxC : nextOpening c K ≤ nextOpening r K := actual_max_opening hmK hcmem hcK
  refine ⟨hmaxC, ?_⟩
  by_cases hrc : r = c
  · subst r
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = nextOpening c K := ⟨nextOpening c K, rfl⟩
    obtain ⟨Nx, hxJ, _, _⟩ := own_opening_phase hx hwxH hJ
    obtain ⟨_, _, hJK, hbJK⟩ := own_opening_phase hb hwBJ hK
    obtain ⟨Nc, hcM, hKM, hcKM⟩ := own_opening_phase hc hcK hM
    have hKMtime : M - K < 3 / 76 := by
      have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19 / 3) hKM hc19 hcKM
      norm_num at h
      exact h
    have hMlo : 1 / 8 < M := lt_trans hKbounds.1 hKM
    have hMhi : M < 40 / 57 := by linarith only [hKbounds.2, hKMtime]
    have hMhi78 : M < 7 / 8 := by linarith only [hMhi]
    have hxb1 : 3 * x < 1 * b := by linarith only [hxb]
    have hxJK : x * (K - J) < 1 / 12 := by
      have h := scaled_gap_mul (a := x) (b := b) (p := 1) (q := 3)
        hJK (by norm_num) (by norm_num) hxb1 hbJK
      norm_num at h
      exact h
    have hxKM : x * (M - K) < 3 / 28 := by
      have h := scaled_gap_mul (a := x) (b := c) (p := 3) (q := 7)
        hKM (by norm_num) (by norm_num) hcx hcKM
      norm_num at h
      exact h
    have hfKM : f * (M - K) < 3 / 28 := by
      have h := scaled_gap_mul (a := f) (b := c) (p := 3) (q := 7)
        hKM (by norm_num) (by norm_num) hfc hcKM
      norm_num at h
      exact h
    have hJM : J < M := lt_trans hJK hKM
    have hxJM : x * (M - J) < 4 / 21 := by
      have hsum : x * (M - J) = x * (K - J) + x * (M - K) := by ring
      linarith only [hsum, hxJK, hxKM]
    have hcMclear : ¬InWay c M := by rw [hM]; exact not_inWay_at_nextOpening hc
    have hxMclear : ¬InWay x M := clear_after_own_exit hx hJM hxJ (by linarith only [hxJM])
    have h1Mclear : ¬InWay 1 M := one_clear_of_bounds hMlo hMhi78
    have hfMprofile : ¬InWay f M ∨ (FreshEntryFace f K M ∧ 12 * x < 7 * f) := by
      by_cases hfM : InWay f M
      · have hfaceF : FreshEntryFace f K M :=
          clear_reader_fresh_face hf hKM (by linarith only [hfKM]) hfclearK hfM
        have h12 : 12 * x < 7 * f := actual_history_f_fresh_at_M_separates_x
          hb hc hf hx hcb hfc hwfD hE hwBE hF hwCF hG hwBG hH hwxH hJ hwBJ hK
          hcK hM hfM
        exact Or.inr ⟨hfaceF, h12⟩
      · exact Or.inl hfM
    obtain ⟨q, hq, hwq, hmq⟩ := actual_step_at_no_first_clear hno hMlo hMhi78
    have hq1 : q ≠ 1 := by intro he; subst q; exact h1Mclear hwq
    have hqc : q ≠ c := by intro he; subst q; exact hcMclear hwq
    have hqx : q ≠ x := by intro he; subst q; exact hxMclear hwq
    refine Or.inr ⟨rfl, M, hM, hKM, hMlo, hMhi, hcMclear, hxMclear, h1Mclear, hfMprofile, ?_⟩
    by_cases hqb : q = b
    · subst q
      obtain ⟨N, hN⟩ : ∃ N : ℝ, N = nextOpening b M := ⟨nextOpening b M, rfl⟩
      have hmMN : IsMove ds M N := by simpa only [← hN] using hmq
      have hstepB := c_only_after_M_b_selected hno hb hc hf hx hxlower hb19 hfmem
        hcb hfc hxb hwfD hE hwBE hF hwCF hG hwBG hH hwxH hJ hwBJ hK hcK hM
        hJM hMlo hMhi hcM hxJ hxJM hwq hN hmMN
      rcases hstepB with ⟨hMN, hNlo, hNhi, hbN, hcN, hxN, h1N, hfExcl, hNcont⟩
      exact Or.inr (Or.inl ⟨N, hN, hMN, hwq, hmMN, hNlo, hNhi,
        hbN, hcN, hxN, h1N, hfExcl, hNcont⟩)
    · by_cases hqf : q = f
      · subst q
        have hfMdata : FreshEntryFace f K M ∧ 12 * x < 7 * f := by
          rcases hfMprofile with hcl | hdata
          · exact (hcl hwq).elim
          · exact hdata
        obtain ⟨P, hP⟩ : ∃ P : ℝ, P = nextOpening f M := ⟨nextOpening f M, rfl⟩
        have hmMP : IsMove ds M P := by simpa only [← hP] using hmq
        have hstepF := c_only_after_M_f_selected hno hb hc hf hx hxlower hb19 hcmem
          hcb hfc hxb hfMdata.2 hJM hMlo hMhi hcM hxJ hxJM hwq hP
        rcases hstepF with ⟨hMP, hPlo, hPhi, hfP, hxP, h1P, hcPsplit, hPcont⟩
        exact Or.inr (Or.inr ⟨hwq, hfMdata.1, hfMdata.2, P, hP, hMP, hmMP, hPlo, hPhi,
          hfP, hxP, h1P, hcPsplit, hPcont⟩)
      · exact Or.inl ⟨q, hMlo, hMhi78, hq, hwq, hmq, hq1, hqb, hqc, hqf, hqx⟩
  · have hr1 : r ≠ 1 := by intro he; subst r; exact h1clearK hwr
    have hrb : r ≠ b := by intro he; subst r; exact hbclearK hwr
    have hrf : r ≠ f := by intro he; subst r; exact hfclearK hwr
    have hrx : r ≠ x := by intro he; subst r; exact hxclearK hwr
    exact Or.inl ⟨hKbounds.1, by linarith only [hKbounds.2], hr, hwr, hmK, hr1, hrb, hrc, hrf, hrx⟩

#print axioms f_only_K_outcome_yields_outsider
#print axioms f_only_c_then_b_step
#print axioms f_only_active_K_forces_outsider
#print axioms c_only_after_M_f_selected
#print axioms c_only_after_M_b_selected
#print axioms c_only_active_K_continues
end N8Review.ZCodeTailKOneActiveDec4CasesV2
