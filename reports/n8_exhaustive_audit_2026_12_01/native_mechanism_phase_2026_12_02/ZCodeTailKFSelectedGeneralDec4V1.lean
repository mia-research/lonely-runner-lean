import ZCodeTailKOneActiveDec4CoreV2
import TailKFreshReaderRollingDec3V8
import TailReturningBRollingDec3V4
import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3

set_option maxHeartbeats 800000

/-! General actual `f`-selected continuation at `K = nextOpening b J` WITHOUT
any `¬InWay c K` or `InWay c K` assumption.
Because `15 * x < 7 * f` depends only on `InWay f K` and the raw prefix (and
transitivity with raw-prefix `7 * f < 3 * c` gives `5 * x < c`), the entire
`r = f` continuation from `L = nextOpening f K` through `M = nextOpening c L`,
`N = nextOpening b M`, `N = nextOpening b L`, fresh `c` re-entry `M2 = nextOpening c N`,
and `N2 = nextOpening b M2` stays strictly inside `(1 / 8, 321 / 380) ⊂ (1 / 8, 7 / 8)`
and closes to `LonelyAt` or a genuine outsider `u ∈ ds \ {1, b, c, f, x}`
simultaneously across:
  (1) `f`-only-active at `K` (`¬InWay c K ∧ InWay f K`),
  (2) both-active at `K` with `c` clear at `L` (including fresh `c` at `N`), and
  (3) both-active at `K` with `c` active at `L`.
The core theorem `f_selected_K_general_resolves` is tail-state-free; the
raw-prefix join `actual_prefix_f_selected_general_join` derives all ratios and
endpoint bounds from the actual `B…H → J(x) → K(b)` history and removes the
`LonelyAt` alternatives inside `(1 / 8, 7 / 8)` via `NoFirstClear ds`. -/
namespace N8Review.ZCodeTailKFSelectedGeneralDec4V1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailFreshOutsiderRollingDec3EntryV4
open N8Review.TailReturningBRollingDec3V4
open N8Review.TailReturningBRollingDec3EntryV5
open N8Review.TailKFreshReaderRollingDec3V8
open N8Review.ZCodeTailKOneActiveDec4CoreV2

/-- A genuine outsider selected at an actual opening `P ∈ (1 / 8, 7 / 8)`. -/
def GenuineOutsiderAt (ds : Finset ℝ) (b c f x P q : ℝ) : Prop :=
  1 / 8 < P ∧ P < 7 / 8 ∧
  q ∈ ds ∧ InWay q P ∧ IsMove ds P (nextOpening q P) ∧
  q ≠ 1 ∧ q ≠ b ∧ q ≠ c ∧ q ≠ f ∧ q ≠ x

/-- Either `P` is lonely or an actual genuine outsider is selected at `P`. -/
def LonelyOrOutsiderAt (ds : Finset ℝ) (b c f x P : ℝ) : Prop :=
  LonelyAt ds P ∨ ∃ q : ℝ, GenuineOutsiderAt ds b c f x P q

/-- Exact short left-edge sliver when a reader clear at `U` freshly enters at `V`. -/
def FreshEntryFace (s U V : ℝ) : Prop :=
  ∃ n : ℤ, (n : ℝ) - 1 / 8 - s * (V - U) < s * U ∧
    s * U ≤ (n : ℝ) - 1 / 8 ∧ |s * V - (n : ℝ)| < 1 / 8

/-- Tail-state-free exhaustive actual-move tree from `L = nextOpening f K`,
requiring no assumption on whether `c` was active or clear at `K`. Every leaf
inside `(1 / 8, 321 / 380)` ends in `LonelyOrOutsiderAt`. -/
def FSelectedGeneralOutcome (ds : Finset ℝ) (b c f x K : ℝ) : Prop :=
  ∃ L : ℝ, L = nextOpening f K ∧ K < L ∧ 1 / 8 < L ∧ L < 74 / 95 ∧
    ¬InWay f L ∧ ¬InWay x L ∧ ¬InWay 1 L ∧
    (LonelyOrOutsiderAt ds b c f x L ∨
     (∃ M : ℝ, M = nextOpening c L ∧ L < M ∧ InWay c L ∧ IsMove ds L M ∧
        1 / 8 < M ∧ M < 311 / 380 ∧
        ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧ ¬InWay 1 M ∧
        (LonelyOrOutsiderAt ds b c f x M ∨
         (∃ N : ℝ, N = nextOpening b M ∧ M < N ∧ InWay b M ∧ IsMove ds M N ∧
            1 / 8 < N ∧ N < 79 / 95 ∧
            ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
            LonelyOrOutsiderAt ds b c f x N))) ∨
     (∃ N : ℝ, N = nextOpening b L ∧ L < N ∧ InWay b L ∧ IsMove ds L N ∧
        1 / 8 < N ∧ N < 301 / 380 ∧
        ¬InWay b N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
        (InWay c L → ¬InWay c N) ∧
        (LonelyOrOutsiderAt ds b c f x N ∨
         (¬InWay c L ∧ InWay c N ∧ FreshEntryFace c L N ∧
          ∃ M2 : ℝ, M2 = nextOpening c N ∧ N < M2 ∧ IsMove ds N M2 ∧
            1 / 8 < M2 ∧ M2 < 79 / 95 ∧
            ¬InWay c M2 ∧ ¬InWay f M2 ∧ ¬InWay x M2 ∧ ¬InWay 1 M2 ∧
            (LonelyOrOutsiderAt ds b c f x M2 ∨
             (∃ N2 : ℝ, N2 = nextOpening b M2 ∧ M2 < N2 ∧
                InWay b M2 ∧ IsMove ds M2 N2 ∧
                1 / 8 < N2 ∧ N2 < 321 / 380 ∧
                ¬InWay b N2 ∧ ¬InWay c N2 ∧ ¬InWay f N2 ∧ ¬InWay x N2 ∧ ¬InWay 1 N2 ∧
                LonelyOrOutsiderAt ds b c f x N2))))))

/-- Extract a single explicit endpoint `P ∈ (K, 321 / 380)` with
`LonelyOrOutsiderAt ds b c f x P` from `FSelectedGeneralOutcome`. -/
theorem f_selected_general_outcome_yields_lonely_or_outsider
    {ds : Finset ℝ} {b c f x K : ℝ}
    (h : FSelectedGeneralOutcome ds b c f x K) :
    ∃ P : ℝ, K < P ∧ 1 / 8 < P ∧ P < 321 / 380 ∧ LonelyOrOutsiderAt ds b c f x P := by
  rcases h with ⟨L, _, hKL, hLlo, hLhi, _, _, _, hL⟩
  rcases hL with hLloO |
      ⟨M, _, hLM, _, _, hMlo, hMhi, _, _, _, _, hM⟩ |
      ⟨N, _, hLN, _, _, hNlo, hNhi, _, _, _, _, _, hN⟩
  · exact ⟨L, hKL, hLlo, by linarith only [hLhi], hLloO⟩
  · rcases hM with hMloO | ⟨N, _, hMN, _, _, hNlo, hNhi, _, _, _, _, _, hNloO⟩
    · exact ⟨M, lt_trans hKL hLM, hMlo, by linarith only [hMhi], hMloO⟩
    · exact ⟨N, lt_trans hKL (lt_trans hLM hMN), hNlo, by linarith only [hNhi], hNloO⟩
  · rcases hN with hNloO | ⟨_, _, _, M2, _, hNM2, _, hM2lo, hM2hi, _, _, _, _, hM2⟩
    · exact ⟨N, lt_trans hKL hLN, hNlo, by linarith only [hNhi], hNloO⟩
    · rcases hM2 with hM2loO | ⟨N2, _, hM2N2, _, _, hN2lo, hN2hi, _, _, _, _, _, hN2loO⟩
      · exact ⟨M2, lt_trans hKL (lt_trans hLN hNM2), hM2lo, by linarith only [hM2hi], hM2loO⟩
      · exact ⟨N2, lt_trans hKL (lt_trans hLN (lt_trans hNM2 hM2N2)),
          hN2lo, hN2hi, hN2loO⟩

/-- Under `NoFirstClear ds`, every `LonelyAt` alternative inside `(1 / 8, 321 / 380)`
is ruled out, yielding an explicit genuine outsider `u ∈ ds \ {1, b, c, f, x}`. -/
theorem f_selected_general_outcome_yields_outsider_of_no_first_clear
    {ds : Finset ℝ} (hno : NoFirstClear ds) {b c f x K : ℝ}
    (h : FSelectedGeneralOutcome ds b c f x K) :
    ∃ P u : ℝ, K < P ∧ P < 321 / 380 ∧ GenuineOutsiderAt ds b c f x P u := by
  obtain ⟨P, hKP, hPlo, hPhi, hres⟩ :=
    f_selected_general_outcome_yields_lonely_or_outsider h
  rcases hres with hlonely | ⟨u, hu⟩
  · have hnot : ¬LonelyAt ds P := by
      have hh := hno (8 * P) (by linarith only [hPlo]) (by linarith only [hPhi])
      simpa only [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)] using hh
    exact (hnot hlonely).elim
  · exact ⟨P, u, hKP, hPhi, hu⟩

/-- Tail-state-free helper for a `c` step followed by an optional `b` step
after `L = nextOpening f K` (reused for both `L → M → N` and `N → M2 → N2`). -/
theorem f_selected_general_c_then_b_step
    {ds : Finset ℝ}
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
      (LonelyOrOutsiderAt ds b c f x M ∨
       (∃ N : ℝ, N = nextOpening b M ∧ M < N ∧ InWay b M ∧ IsMove ds M N ∧
          1 / 8 < N ∧ N < M + 1 / 76 ∧
          ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
          LonelyOrOutsiderAt ds b c f x N)) := by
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
  refine ⟨hUM, hMlo, hMhiU, hcMclear, hfMclear, hxMclear, h1Mclear, ?_⟩
  rcases step_or_lonely ds M with hlonelyM | ⟨s, hs, hws, hms⟩
  · exact Or.inl (Or.inl hlonelyM)
  · have hs1 : s ≠ 1 := by intro he; subst s; exact h1Mclear hws
    have hsc : s ≠ c := by intro he; subst s; exact hcMclear hws
    have hsf : s ≠ f := by intro he; subst s; exact hfMclear hws
    have hsx : s ≠ x := by intro he; subst s; exact hxMclear hws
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
      have hfNclear : ¬InWay f N :=
        clear_after_own_exit hf (lt_trans hLM hMN) hfL (by linarith only [hfLN])
      have hxJN : x * (N - J) < 5 / 12 := by
        have hsum : x * (N - J) = x * (M - J) + x * (N - M) := by ring
        linarith only [hsum, hxJM, hxMN]
      have hxNclear : ¬InWay x N :=
        clear_after_own_exit hx (lt_trans hJM hMN) hxJ (by linarith only [hxJN])
      have h1Nclear : ¬InWay 1 N := one_clear_of_bounds hNlo hNhi
      refine Or.inr ⟨N, hN, hMN, hws, hmMN, hNlo, hNhiM,
        hbNclear, hcNclear, hfNclear, hxNclear, h1Nclear, ?_⟩
      rcases step_or_lonely ds N with hlonelyN | ⟨t, ht, hwt, hmt⟩
      · exact Or.inl hlonelyN
      · have ht1 : t ≠ 1 := by intro he; subst t; exact h1Nclear hwt
        have htb : t ≠ b := by intro he; subst t; exact hbNclear hwt
        have htc : t ≠ c := by intro he; subst t; exact hcNclear hwt
        have htf : t ≠ f := by intro he; subst t; exact hfNclear hwt
        have htx : t ≠ x := by intro he; subst t; exact hxNclear hwt
        exact Or.inr ⟨t, hNlo, hNhi, ht, hwt, hmt, ht1, htb, htc, htf, htx⟩
    · exact Or.inl (Or.inr ⟨s, hMlo, hMhi, hs, hws, hms, hs1, hsb, hsc, hsf, hsx⟩)

/-- General tail-state-free continuation from `L = nextOpening f K` when `f` is
active at `K` and selected (`K → L`), with NO assumption on `InWay c K` or
`¬InWay c K` and NO `NoFirstClear` premise. Covers `f`-only-active, H1's
`c`-clear-at-`L` (including fresh `c` re-entry at `N`), and `c`-active-at-`L`. -/
theorem f_selected_K_general_resolves
    {ds : Finset ℝ}
    (hmin : ∀ u : ℝ, u ∈ ds → (1 : ℝ) ≤ u)
    {b c f x H J K : ℝ}
    (hbmem : b ∈ ds) (hcmem : c ∈ ds) (hfmem : f ∈ ds) (hxmem : x ∈ ds)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b)
    (hxf : 15 * x < 7 * f) (hxc : 5 * x < c)
    (hHlo : 1 / 8 < H) (hHhi : H < 91 / 228)
    (hwxH : InWay x H) (hJ : J = nextOpening x H)
    (hwBJ : InWay b J) (hK : K = nextOpening b J)
    (hfK : InWay f K) :
    FSelectedGeneralOutcome ds b c f x K := by
  have hb : 0 < b := by linarith only [hmin b hbmem]
  have hc : 0 < c := by linarith only [hmin c hcmem]
  have hf : 0 < f := by linarith only [hmin f hfmem]
  have hx : 0 < x := by linarith only [hmin x hxmem]
  have hxlower : 1 ≤ x := hmin x hxmem
  have hKbounds := actual_HJK_endpoint_bound hb19 hxlower hHlo hHhi hwxH hJ hwBJ hK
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
  refine ⟨L, hL, hKL, hLlo, hLhi, hfLclear, hxLclear, h1Lclear, ?_⟩
  rcases step_or_lonely ds L with hlonelyL | ⟨q, hq, hwq, hmq⟩
  · exact Or.inl (Or.inl hlonelyL)
  · have hq1 : q ≠ 1 := by intro he; subst q; exact h1Lclear hwq
    have hqf : q ≠ f := by intro he; subst q; exact hfLclear hwq
    have hqx : q ≠ x := by intro he; subst q; exact hxLclear hwq
    by_cases hqc : q = c
    · subst q
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = nextOpening c L := ⟨nextOpening c L, rfl⟩
      have hmLM : IsMove ds L M := by simpa only [← hM] using hmq
      have hstep := f_selected_general_c_then_b_step (ds := ds)
        hb hc hf hx hb19 hc19 hcb hfc hxb hxc
        hJL le_rfl hfL hxJ (by rw [sub_self, mul_zero]; norm_num) (by linarith only [hxJL])
        hLlo (by linarith only [hLhi]) hwq hM
      rcases hstep with ⟨hLM, hMlo, hMhiL, hcMclear, hfMclear, hxMclear, h1Mclear, hMcont⟩
      have hMhi : M < 311 / 380 := by linarith only [hLhi, hMhiL]
      refine Or.inr (Or.inl ⟨M, hM, hLM, hwq, hmLM, hMlo, hMhi,
        hcMclear, hfMclear, hxMclear, h1Mclear, ?_⟩)
      rcases hMcont with hMres | ⟨N, hN, hMN, hwbM, hmMN, hNlo, hNhiM,
          hbN, hcN, hfN, hxN, h1N, hNres⟩
      · exact Or.inl hMres
      · exact Or.inr ⟨N, hN, hMN, hwbM, hmMN, hNlo, by linarith only [hMhi, hNhiM],
          hbN, hcN, hfN, hxN, h1N, hNres⟩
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
        have hxNclear : ¬InWay x N :=
          clear_after_own_exit hx (lt_trans hJL hLN) hxJ (by linarith only [hxJN])
        have h1Nclear : ¬InWay 1 N := one_clear_of_bounds hNlo hNhi78
        have hcExcl : InWay c L → ¬InWay c N := by
          intro hwcL
          exact active_reader_at_J_clears_at_K hb hc hcmem (by linarith only [hcb, hb])
            hwq hwcL hmLN hN
        refine Or.inr (Or.inr ⟨N, hN, hLN, hwq, hmLN, hNlo, hNhi,
          hbNclear, hfNclear, hxNclear, h1Nclear, hcExcl, ?_⟩)
        rcases step_or_lonely ds N with hlonelyN | ⟨s, hs, hws, hms⟩
        · exact Or.inl (Or.inl hlonelyN)
        · have hs1 : s ≠ 1 := by intro he; subst s; exact h1Nclear hws
          have hsb : s ≠ b := by intro he; subst s; exact hbNclear hws
          have hsf : s ≠ f := by intro he; subst s; exact hfNclear hws
          have hsx : s ≠ x := by intro he; subst s; exact hxNclear hws
          by_cases hsc : s = c
          · subst s
            have hcLclear : ¬InWay c L := fun hwcL => hcExcl hwcL hws
            have hfaceC : FreshEntryFace c L N :=
              clear_reader_fresh_face hc hLN (by linarith only [hcLN]) hcLclear hws
            obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, M2 = nextOpening c N := ⟨nextOpening c N, rfl⟩
            have hmNM2 : IsMove ds N M2 := by simpa only [← hM2] using hms
            have hstep2 := f_selected_general_c_then_b_step (ds := ds)
              hb hc hf hx hb19 hc19 hcb hfc hxb hxc
              hJL hLN.le hfL hxJ hfLN hxJN hNlo hNhi hws hM2
            rcases hstep2 with ⟨hNM2, hM2lo, hM2hiN, hcM2, hfM2, hxM2, h1M2, hM2cont⟩
            have hM2hi : M2 < 79 / 95 := by linarith only [hNhi, hM2hiN]
            refine Or.inr ⟨hcLclear, hws, hfaceC, M2, hM2, hNM2, hmNM2, hM2lo, hM2hi,
              hcM2, hfM2, hxM2, h1M2, ?_⟩
            rcases hM2cont with hM2res | ⟨N2, hN2, hM2N2, hwbM2, hmM2N2, hN2lo, hN2hiM2,
                hbN2, hcN2, hfN2, hxN2, h1N2, hN2res⟩
            · exact Or.inl hM2res
            · exact Or.inr ⟨N2, hN2, hM2N2, hwbM2, hmM2N2, hN2lo, by linarith only [hM2hi, hN2hiM2],
                hbN2, hcN2, hfN2, hxN2, h1N2, hN2res⟩
          · exact Or.inl (Or.inr ⟨s, hNlo, hNhi78, hs, hws, hms, hs1, hsb, hsc, hsf, hsx⟩)
      · exact Or.inl (Or.inr ⟨q, hLlo, hLhi78, hq, hwq, hmq, hq1, hqb, hqc, hqf, hqx⟩)

/-- Raw-prefix producer join for general `f`-selected `K = nextOpening b J`:
derives `7 * f < 3 * c`, `3 * x < b`, `¬InWay f H`, `15 * x < 7 * f`, `5 * x < c`,
and `1 / 8 < H < 91 / 228` directly from the actual raw `B…H → J(x) → K(b)`
history and `InWay f K` alone (no `InWay c K` or `¬InWay c K` assumption).
Whenever `q = b` at `J` and the actual `K` selector is `r = f`, every
continuation forces an explicit genuine outsider `u ∈ ds \ {1, b, c, f, x}`
strictly inside `(K, 321 / 380) ⊂ (1 / 8, 7 / 8)`. -/
theorem actual_prefix_f_selected_general_join
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u ∈ ds → (1 : ℝ) ≤ u)
    {b c f x B C D E F G H J : ℝ}
    (hbmem : b ∈ ds) (hcmem : c ∈ ds) (hfmem : f ∈ ds) (hxmem : x ∈ ds)
    (hxb : x ≠ b) (hxc : x ≠ c) (hxf : x ≠ f) (hx1 : x ≠ 1)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c) (hcb : 3 * c < b)
    (hElo : 1 / 8 < E) (hEhi : E < 1 / 3)
    (hwbT : InWay b (1 / 8)) (hB : B = nextOpening b (1 / 8))
    (hmTB : IsMove ds (1 / 8) B)
    (hwcB : InWay c B) (hC : C = nextOpening c B)
    (hwbC : InWay b C) (hmBC : IsMove ds B C) (hD : D = nextOpening b C)
    (hwfD : InWay f D) (hE : E = nextOpening f D) (hmDE : IsMove ds D E)
    (hwbE : InWay b E) (hF : F = nextOpening b E) (hmEF : IsMove ds E F)
    (hwcF : InWay c F)
    (hfreshC : ¬InWay f (nextOpening c (nextOpening b (1 / 8))))
    (hclearcE : ¬InWay c E)
    (hG : G = nextOpening c F) (hmFG : IsMove ds F G)
    (hwBG : InWay b G) (hH : H = nextOpening b G) (hmGH : IsMove ds G H)
    (hwxH : InWay x H) (hJ : J = nextOpening x H) (hmHJ : IsMove ds H J)
    (hwBJ : InWay b J) :
    ∃ q ∈ ds, q ≠ x ∧ q ≠ 1 ∧ InWay q J ∧
      IsMove ds J (nextOpening q J) ∧ nextOpening b J ≤ nextOpening q J ∧
      (q = b → ∃ K : ℝ, K = nextOpening b J ∧
        1 / 8 < K ∧ K < 7 / 8 ∧ ¬InWay b K ∧ ¬InWay x K ∧ ¬InWay 1 K ∧
        ∃ r ∈ ds, InWay r K ∧ IsMove ds K (nextOpening r K) ∧
          (r = f →
            7 * f < 3 * c ∧ 3 * x < b ∧ ¬InWay f H ∧ 15 * x < 7 * f ∧ 5 * x < c ∧
            FSelectedGeneralOutcome ds b c f x K ∧
            ∃ P u : ℝ, K < P ∧ P < 321 / 380 ∧ GenuineOutsiderAt ds b c f x P u)) := by
  have hb : 0 < b := by linarith only [hmin b hbmem]
  have hc : 0 < c := by linarith only [hmin c hcmem]
  have hf : 0 < f := by linarith only [hmin f hfmem]
  have hx : 0 < x := by linarith only [hmin x hxmem]
  have hfreshC' : ¬InWay f C := by simpa only [hB, hC] using hfreshC
  have hratios := actual_event_ratios hb hc hf hwcB hC hwbC hD hwfD hE
    hwbE hF hwcF hcb hfreshC' hclearcE
  have hlate := actual_bcf_history_b_return_forces_late_x hno hmin
    hbmem hcmem hfmem hxmem hxb hxc hxf hx1 hb19 hc19 hElo hEhi
    hwfD hE hmDE hwbE hF hmEF hwcF hG hmFG hwBG hH hmGH
    hwxH hJ hmHJ hwBJ
  obtain ⟨_, _, hEF, hbEF⟩ := own_opening_phase hb hwbE hF
  obtain ⟨_, _, hFG, hcFG⟩ := own_opening_phase hc hwcF hG
  obtain ⟨_, _, hGH, hbGH⟩ := own_opening_phase hb hwBG hH
  have hHlo : 1 / 8 < H := lt_trans hElo (lt_trans hEF (lt_trans hFG hGH))
  have hEFtime : F - E < 1 / 76 := by
    have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19) hEF hb19 hbEF
    norm_num at h
    exact h
  have hFGtime : G - F < 3 / 76 := by
    have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19 / 3) hFG hc19 hcFG
    norm_num at h
    exact h
  have hGHtime : H - G < 1 / 76 := by
    have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19) hGH hb19 hbGH
    norm_num at h
    exact h
  have hHhi : H < 91 / 228 := by linarith only [hEhi, hEFtime, hFGtime, hGHtime]
  have hprefix := actual_prefix_qb_resolves_at_K hno hmin
    hbmem hcmem hfmem hxmem hxb hxc hxf hx1 hb19 hc19 hcb hElo hEhi
    hwbT hB hmTB hwcB hC hwbC hmBC hD hwfD hE hmDE hwbE hF hmEF
    hwcF hfreshC hclearcE hG hmFG hwBG hH hmGH hwxH hJ hmHJ hwBJ
  rcases hprefix with ⟨q, hq, hqx, hq1, hwq, hmq, hqmax, hcont⟩
  refine ⟨q, hq, hqx, hq1, hwq, hmq, hqmax, ?_⟩
  intro hqb
  subst q
  rcases hcont rfl with ⟨K, hK, hKlo, hKhi, hbclear, hxclear, h1clear,
    _, _, r, hr, hwr, hmK, _⟩
  refine ⟨K, hK, hKlo, hKhi, hbclear, hxclear, h1clear, r, hr, hwr, hmK, ?_⟩
  intro hrf
  have hfK : InWay f K := by simpa only [hrf] using hwr
  have hsepF := actual_history_f_active_K_separates_x hb hc hf hx hcb hratios.1
    hwfD hE hwbE hF hwcF hG hwBG hH hwxH hJ hwBJ hK hfK
  have hout := f_selected_K_general_resolves hmin hbmem hcmem hfmem hxmem
    hb19 hc19 hcb hratios.1 hlate.1 hsepF.2.1 hsepF.2.2 hHlo hHhi
    hwxH hJ hwBJ hK hfK
  exact ⟨hratios.1, hlate.1, hsepF.1, hsepF.2.1, hsepF.2.2, hout,
    f_selected_general_outcome_yields_outsider_of_no_first_clear hno hout⟩

#print axioms f_selected_general_outcome_yields_lonely_or_outsider
#print axioms f_selected_general_outcome_yields_outsider_of_no_first_clear
#print axioms f_selected_general_c_then_b_step
#print axioms f_selected_K_general_resolves
#print axioms actual_prefix_f_selected_general_join
end N8Review.ZCodeTailKFSelectedGeneralDec4V1
