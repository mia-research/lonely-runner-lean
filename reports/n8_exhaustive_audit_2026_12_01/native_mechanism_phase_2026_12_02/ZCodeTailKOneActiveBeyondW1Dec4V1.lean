import ZCodeTailKOneActiveDec4CoreV2

set_option maxHeartbeats 800000

/-! Beyond-first-window resolution of the three Case-A fresh-`f`-selected leaves
(A1, A2, A3) from `ZCodeTailKOneActiveDec4CasesV2`, WITHOUT demanding
`NoFirstClear` past `7 / 8` and WITHOUT imposing any universal first-window
bound, time floor, clock, or move budget.
Instead, each native continuation uses `step_or_lonely` (`LonelyAt ds Q ∨
actual step`) and explicitly accounts for anchor `1`'s actual return on
`(7 / 8, 9 / 8)` (`nextOpening 1 Q = 9 / 8`). Every branch of A1, A2, and A3
resolves strictly below `9 / 8` (at most `2357 / 2508`) into one of:
  (1) `LonelyAt ds Q` (actual positive isolation),
  (2) an actual genuine outsider `u ∈ ds \ {1, b, c, f, x}`, or
  (3) an actual anchor-`1` return `IsMove ds Q (9 / 8)` with `7 / 8 < Q < 9 / 8`.
When `1 ∈ ds` and `7 / 8 < Q < 9 / 8`, `anchor_one_excludes_fast_selector`
further shows that neither `b` nor `c` can beat `nextOpening 1 Q = 9 / 8`. -/
namespace N8Review.ZCodeTailKOneActiveBeyondW1Dec4V1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ZCodeTailKOneActiveDec4CoreV2

/-- A genuine outsider selected at an actual instant `Q` (without requiring
`Q < 7 / 8`). -/
def GenuineOutsiderAtAny (ds : Finset ℝ) (b c f x Q u : ℝ) : Prop :=
  u ∈ ds ∧ InWay u Q ∧ IsMove ds Q (nextOpening u Q) ∧
  u ≠ 1 ∧ u ≠ b ∧ u ≠ c ∧ u ≠ f ∧ u ≠ x

/-- Exact actual return of anchor `1` on `(7 / 8, 9 / 8)`, moving to `9 / 8`. -/
def AnchorReturnAt (ds : Finset ℝ) (Q : ℝ) : Prop :=
  7 / 8 < Q ∧ Q < 9 / 8 ∧ InWay 1 Q ∧ IsMove ds Q (9 / 8)

/-- Exact short left-edge sliver when a reader clear at `U` freshly enters at `V`. -/
def FreshEntryFace (s U V : ℝ) : Prop :=
  ∃ n : ℤ, (n : ℝ) - 1 / 8 - s * (V - U) < s * U ∧
    s * U ≤ (n : ℝ) - 1 / 8 ∧ |s * V - (n : ℝ)| < 1 / 8

/-- Tail-state-free beyond-first-window outcome at `Q`: positive isolation
(`LonelyAt`), genuine outsider outside `{1, b, c, f, x}`, or actual anchor-`1`
return to `9 / 8`. -/
def BeyondW1ResolvedAt (ds : Finset ℝ) (b c f x Q : ℝ) : Prop :=
  LonelyAt ds Q ∨
  (∃ u : ℝ, GenuineOutsiderAtAny ds b c f x Q u) ∨
  AnchorReturnAt ds Q

/-- Anchor `1` is clear on the closed first window `[1 / 8, 7 / 8]`. -/
theorem one_clear_of_closed_first_window {Q : ℝ}
    (hlo : 1 / 8 ≤ Q) (hhi : Q ≤ 7 / 8) : ¬InWay 1 Q := by
  apply not_inWay_iff.mpr
  apply clear_of_window (0 : ℤ)
  · norm_num
    linarith only [hlo]
  · norm_num
    linarith only [hhi]

/-- Strictly inside `(7 / 8, 9 / 8)`, anchor `1` is active around integer `1`
and its exact next opening is `9 / 8`. -/
theorem anchor_one_inWay_and_nextOpening {Q : ℝ}
    (hlo : 7 / 8 < Q) (hhi : Q < 9 / 8) :
    InWay 1 Q ∧ nextOpening 1 Q = 9 / 8 := by
  have hnear : |(1 : ℝ) * Q - ((1 : ℤ) : ℝ)| < 1 / 8 := by
    rw [abs_lt]
    push_cast
    constructor <;> linarith only [hlo, hhi]
  have hw : InWay 1 Q :=
    lt_of_le_of_lt (Fresh.Cascade.distInt_le ((1 : ℝ) * Q) (1 : ℤ)) hnear
  have hopen : nextOpening 1 Q = 9 / 8 := by
    rw [nextOpening_eq hnear]
    norm_num
  exact ⟨hw, hopen⟩

/-- When `1 ∈ ds` and `7 / 8 < Q < 9 / 8`, no active reader whose next opening
lies strictly before `9 / 8` can win the actual maximum at `Q`. -/
theorem anchor_one_excludes_fast_selector {ds : Finset ℝ} {s Q : ℝ}
    (h1mem : (1 : ℝ) ∈ ds) (hQlo : 7 / 8 < Q) (hQhi : Q < 9 / 8)
    (hm : IsMove ds Q (nextOpening s Q)) (hlt : nextOpening s Q < 9 / 8) :
    False := by
  obtain ⟨hw1, hopen1⟩ := anchor_one_inWay_and_nextOpening hQlo hQhi
  have hmax : nextOpening 1 Q ≤ nextOpening s Q := actual_max_opening hm h1mem hw1
  rw [hopen1] at hmax
  linarith only [hmax, hlt]

/-- Whenever `{b, c, f, x}` are all clear at `Q ∈ (1 / 8, 9 / 8)`, `Q` is
lonely, selects a genuine outsider outside `{1, b, c, f, x}`, or triggers
anchor `1`'s actual return `IsMove ds Q (9 / 8)`. -/
theorem resolve_four_clear_beyond_w1 {ds : Finset ℝ} {b c f x Q : ℝ}
    (hQlo : 1 / 8 < Q) (hQhi : Q < 9 / 8)
    (hbQ : ¬InWay b Q) (hcQ : ¬InWay c Q) (hfQ : ¬InWay f Q) (hxQ : ¬InWay x Q) :
    BeyondW1ResolvedAt ds b c f x Q := by
  rcases step_or_lonely ds Q with hl | ⟨u, hu, hwu, hmu⟩
  · exact Or.inl hl
  · have hub : u ≠ b := by intro he; subst u; exact hbQ hwu
    have huc : u ≠ c := by intro he; subst u; exact hcQ hwu
    have huf : u ≠ f := by intro he; subst u; exact hfQ hwu
    have hux : u ≠ x := by intro he; subst u; exact hxQ hwu
    by_cases hu1 : u = 1
    · subst u
      have hQgt : 7 / 8 < Q := by
        by_contra hle
        exact one_clear_of_closed_first_window (by linarith only [hQlo])
          (le_of_not_gt hle) hwu
      obtain ⟨_, hopen1⟩ := anchor_one_inWay_and_nextOpening hQgt hQhi
      have hm98 : IsMove ds Q (9 / 8) := by simpa only [hopen1] using hmu
      exact Or.inr (Or.inr ⟨hQgt, hQhi, hwu, hm98⟩)
    · exact Or.inr (Or.inl ⟨u, hu, hwu, hmu, hu1, hub, huc, huf, hux⟩)

/-- Unified beyond-first-window `c → b` continuation for all three Case-A leaves
(A1, A2, A3-c, and the fresh-`c` subcase of A3-b): given `U < 2225 / 2508` with
`f` opened at `P ≤ U` (`f * (U - P) < 1 / 28`), `x` opened at `J < P`
(`x * (U - J) < 477 / 924`), and `InWay c U`, advancing to `M = nextOpening c U`
(`M < 2324 / 2508 < 9 / 8`) clears `{c, f, x}` and resolves at `M` or at
`N = nextOpening b M < 2357 / 2508 < 9 / 8` to `BeyondW1ResolvedAt`.
Moreover, if `1 ∈ ds`, selecting `b` at `M` forces `M ≤ 7 / 8`. -/
theorem beyond_w1_c_then_b_step
    {ds : Finset ℝ}
    {b c f x J P U M : ℝ} {Nf Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hcx : 7 * x < 3 * c)
    (hJP : J < P) (hPU : P ≤ U)
    (hfP : f * P = (Nf : ℝ) + 1 / 8) (hxJ : x * J = (Nx : ℝ) + 1 / 8)
    (hfPU : f * (U - P) < 1 / 28) (hxJU : x * (U - J) < 477 / 924)
    (hUlo : 1 / 8 < U) (hUhi : U < 2225 / 2508)
    (hwcU : InWay c U) (hM : M = nextOpening c U) :
    U < M ∧ 1 / 8 < M ∧ M < 2324 / 2508 ∧
      ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧
      (BeyondW1ResolvedAt ds b c f x M ∨
       (∃ N : ℝ, N = nextOpening b M ∧ M < N ∧ InWay b M ∧ IsMove ds M N ∧
          ((1 : ℝ) ∈ ds → M ≤ 7 / 8) ∧
          1 / 8 < N ∧ N < 2357 / 2508 ∧
          ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧
          BeyondW1ResolvedAt ds b c f x N)) := by
  obtain ⟨Nc, hcM, hUM, hcUM⟩ := own_opening_phase hc hwcU hM
  have hUMtime : M - U < 3 / 76 := by
    have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19 / 3) hUM hc19 hcUM
    norm_num at h
    exact h
  have hMlo : 1 / 8 < M := lt_trans hUlo hUM
  have hMhi : M < 2324 / 2508 := by linarith only [hUhi, hUMtime]
  have hMhi98 : M < 9 / 8 := by linarith only [hMhi]
  have hcb1 : 3 * c < 1 * b := by linarith only [hcb]
  have hfb1 : 7 * f < 1 * b := by linarith only [hfc, hcb]
  have hxb1 : 3 * x < 1 * b := by linarith only [hxb]
  have hfUM : f * (M - U) < 3 / 28 := by
    have h := scaled_gap_mul (a := f) (b := c) (p := 3) (q := 7)
      hUM (by norm_num) (by norm_num) hfc hcUM
    norm_num at h
    exact h
  have hxUM : x * (M - U) < 3 / 28 := by
    have h := scaled_gap_mul (a := x) (b := c) (p := 3) (q := 7)
      hUM (by norm_num) (by norm_num) hcx hcUM
    norm_num at h
    exact h
  have hPM : P < M := lt_of_le_of_lt hPU hUM
  have hJM : J < M := lt_trans hJP hPM
  have hfPM : f * (M - P) < 1 / 7 := by
    have hsum : f * (M - P) = f * (U - P) + f * (M - U) := by ring
    linarith only [hsum, hfPU, hfUM]
  have hxJM : x * (M - J) < 576 / 924 := by
    have hsum : x * (M - J) = x * (U - J) + x * (M - U) := by ring
    linarith only [hsum, hxJU, hxUM]
  have hcMclear : ¬InWay c M := by rw [hM]; exact not_inWay_at_nextOpening hc
  have hfMclear : ¬InWay f M := clear_after_own_exit hf hPM hfP (by linarith only [hfPM])
  have hxMclear : ¬InWay x M := clear_after_own_exit hx hJM hxJ (by linarith only [hxJM])
  refine ⟨hUM, hMlo, hMhi, hcMclear, hfMclear, hxMclear, ?_⟩
  rcases step_or_lonely ds M with hlonelyM | ⟨t, ht, hwt, hmt⟩
  · exact Or.inl (Or.inl hlonelyM)
  · have htc : t ≠ c := by intro he; subst t; exact hcMclear hwt
    have htf : t ≠ f := by intro he; subst t; exact hfMclear hwt
    have htx : t ≠ x := by intro he; subst t; exact hxMclear hwt
    by_cases ht1 : t = 1
    · subst t
      have hMgt : 7 / 8 < M := by
        by_contra hle
        exact one_clear_of_closed_first_window (by linarith only [hMlo])
          (le_of_not_gt hle) hwt
      obtain ⟨_, hopen1⟩ := anchor_one_inWay_and_nextOpening hMgt hMhi98
      have hm98 : IsMove ds M (9 / 8) := by simpa only [hopen1] using hmt
      exact Or.inl (Or.inr (Or.inr ⟨hMgt, hMhi98, hwt, hm98⟩))
    · by_cases htb : t = b
      · subst t
        obtain ⟨N, hN⟩ : ∃ N : ℝ, N = nextOpening b M := ⟨nextOpening b M, rfl⟩
        have hmMN : IsMove ds M N := by simpa only [← hN] using hmt
        obtain ⟨_, _, hMN, hbMN⟩ := own_opening_phase hb hwt hN
        have hMNtime : N - M < 1 / 76 := by
          have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19) hMN hb19 hbMN
          norm_num at h
          exact h
        have hNlo : 1 / 8 < N := lt_trans hMlo hMN
        have hNhi : N < 2357 / 2508 := by linarith only [hMhi, hMNtime]
        have hNhi98 : N < 9 / 8 := by linarith only [hNhi]
        have hMle78 : (1 : ℝ) ∈ ds → M ≤ 7 / 8 := by
          intro h1mem
          by_contra hgt
          have hMgt : 7 / 8 < M := lt_of_not_ge hgt
          have hlt98 : nextOpening b M < 9 / 8 := by rw [← hN]; exact hNhi98
          exact anchor_one_excludes_fast_selector h1mem hMgt hMhi98 hmt hlt98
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
        have hfPN : f * (N - P) < 5 / 28 := by
          have hsum : f * (N - P) = f * (M - P) + f * (N - M) := by ring
          linarith only [hsum, hfPM, hfMN]
        have hfNclear : ¬InWay f N :=
          clear_after_own_exit hf (lt_trans hPM hMN) hfP (by linarith only [hfPN])
        have hxJN : x * (N - J) < 653 / 924 := by
          have hsum : x * (N - J) = x * (M - J) + x * (N - M) := by ring
          linarith only [hsum, hxJM, hxMN]
        have hxNclear : ¬InWay x N :=
          clear_after_own_exit hx (lt_trans hJM hMN) hxJ (by linarith only [hxJN])
        have hNres := resolve_four_clear_beyond_w1 (ds := ds) hNlo hNhi98
          hbNclear hcNclear hfNclear hxNclear
        exact Or.inr ⟨N, hN, hMN, hwt, hmMN, hMle78, hNlo, hNhi,
          hbNclear, hcNclear, hfNclear, hxNclear, hNres⟩
      · exact Or.inl (Or.inr (Or.inl ⟨t, ht, hwt, hmt, ht1, htb, htc, htf, htx⟩))

/-- Resolution of Case-A Leaf A1 (`P < 773 / 912`, `s = c` selected at `P`)
beyond `7 / 8` without demanding `NoFirstClear` past `7 / 8`. -/
theorem leaf_A1_resolves_beyond_w1
    {ds : Finset ℝ}
    {b c f x J P M2 : ℝ} {Nf Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hcx : 7 * x < 3 * c)
    (hJP : J < P) (hPlo : 1 / 8 < P) (hPhi : P < 773 / 912)
    (hfP : f * P = (Nf : ℝ) + 1 / 8) (hxJ : x * J = (Nx : ℝ) + 1 / 8)
    (hxJP : x * (P - J) < 113 / 336)
    (hwcP : InWay c P) (hM2 : M2 = nextOpening c P) :
    P < M2 ∧ 1 / 8 < M2 ∧ M2 < 2324 / 2508 ∧
      ¬InWay c M2 ∧ ¬InWay f M2 ∧ ¬InWay x M2 ∧
      (BeyondW1ResolvedAt ds b c f x M2 ∨
       (∃ N2 : ℝ, N2 = nextOpening b M2 ∧ M2 < N2 ∧ InWay b M2 ∧ IsMove ds M2 N2 ∧
          ((1 : ℝ) ∈ ds → M2 ≤ 7 / 8) ∧
          1 / 8 < N2 ∧ N2 < 2357 / 2508 ∧
          ¬InWay b N2 ∧ ¬InWay c N2 ∧ ¬InWay f N2 ∧ ¬InWay x N2 ∧
          BeyondW1ResolvedAt ds b c f x N2)) := by
  exact beyond_w1_c_then_b_step hb hc hf hx hb19 hc19 hcb hfc hxb hcx
    hJP le_rfl hfP hxJ (by rw [sub_self, mul_zero]; norm_num) (by linarith only [hxJP])
    hPlo (by linarith only [hPhi]) hwcP hM2

/-- Resolution of Case-A Leaf A2 (`N' < 785 / 912`, fresh `t = c` selected at
`N' = nextOpening b P`) beyond `7 / 8`. -/
theorem leaf_A2_resolves_beyond_w1
    {ds : Finset ℝ}
    {b c f x J P N' M2 : ℝ} {Nf Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hcx : 7 * x < 3 * c)
    (hJP : J < P) (hPN' : P < N') (hN'lo : 1 / 8 < N') (hN'hi : N' < 785 / 912)
    (hfP : f * P = (Nf : ℝ) + 1 / 8) (hxJ : x * J = (Nx : ℝ) + 1 / 8)
    (hfPN' : f * (N' - P) < 1 / 28) (hxJN' : x * (N' - J) < 141 / 336)
    (hwcN' : InWay c N') (hM2 : M2 = nextOpening c N') :
    N' < M2 ∧ 1 / 8 < M2 ∧ M2 < 2324 / 2508 ∧
      ¬InWay c M2 ∧ ¬InWay f M2 ∧ ¬InWay x M2 ∧
      (BeyondW1ResolvedAt ds b c f x M2 ∨
       (∃ N2 : ℝ, N2 = nextOpening b M2 ∧ M2 < N2 ∧ InWay b M2 ∧ IsMove ds M2 N2 ∧
          ((1 : ℝ) ∈ ds → M2 ≤ 7 / 8) ∧
          1 / 8 < N2 ∧ N2 < 2357 / 2508 ∧
          ¬InWay b N2 ∧ ¬InWay c N2 ∧ ¬InWay f N2 ∧ ¬InWay x N2 ∧
          BeyondW1ResolvedAt ds b c f x N2)) := by
  exact beyond_w1_c_then_b_step hb hc hf hx hb19 hc19 hcb hfc hxb hcx
    hJP hPN'.le hfP hxJ hfPN' (by linarith only [hxJN'])
    hN'lo (by linarith only [hN'hi]) hwcN' hM2

/-- Resolution of Case-A Leaf A3 (`P' < 548 / 627`, `t = c` or `t = b` at
`P' = nextOpening f N`) beyond `7 / 8`, including honest fresh `c` re-entry
after `P' → N' = nextOpening b P'`. Every leaf resolves below `2357 / 2508 < 9 / 8`
into `BeyondW1ResolvedAt` (`LonelyAt`, genuine outsider, or anchor-`1` return). -/
theorem leaf_A3_resolves_beyond_w1
    {ds : Finset ℝ}
    {b c f x J P' t : ℝ} {Nf Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hcx : 7 * x < 3 * c)
    (hJP' : J < P') (hP'lo : 1 / 8 < P') (hP'hi : P' < 548 / 627)
    (hfP' : f * P' = (Nf : ℝ) + 1 / 8) (hxJ : x * J = (Nx : ℝ) + 1 / 8)
    (hxJP' : x * (P' - J) < 100 / 231)
    (hwt : InWay t P')
    (htbc : t = b ∨ t = c) :
    ∃ Q : ℝ, P' < Q ∧ 1 / 8 < Q ∧ Q < 2357 / 2508 ∧
      BeyondW1ResolvedAt ds b c f x Q := by
  rcases htbc with htb | htc
  · subst t
    obtain ⟨N', hN'⟩ : ∃ N' : ℝ, N' = nextOpening b P' := ⟨nextOpening b P', rfl⟩
    obtain ⟨_, _, hP'N', hbP'N'⟩ := own_opening_phase hb hwt hN'
    have hP'N'time : N' - P' < 1 / 76 := by
      have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19) hP'N' hb19 hbP'N'
      norm_num at h
      exact h
    have hN'lo : 1 / 8 < N' := lt_trans hP'lo hP'N'
    have hN'hi : N' < 2225 / 2508 := by linarith only [hP'hi, hP'N'time]
    have hN'hi98 : N' < 9 / 8 := by linarith only [hN'hi]
    have hfb1 : 7 * f < 1 * b := by linarith only [hfc, hcb]
    have hxb1 : 3 * x < 1 * b := by linarith only [hxb]
    have hfP'N' : f * (N' - P') < 1 / 28 := by
      have h := scaled_gap_mul (a := f) (b := b) (p := 1) (q := 7)
        hP'N' (by norm_num) (by norm_num) hfb1 hbP'N'
      norm_num at h
      exact h
    have hxP'N' : x * (N' - P') < 1 / 12 := by
      have h := scaled_gap_mul (a := x) (b := b) (p := 1) (q := 3)
        hP'N' (by norm_num) (by norm_num) hxb1 hbP'N'
      norm_num at h
      exact h
    have hxJN' : x * (N' - J) < 477 / 924 := by
      have hsum : x * (N' - J) = x * (P' - J) + x * (N' - P') := by ring
      linarith only [hsum, hxJP', hxP'N']
    have hbN'clear : ¬InWay b N' := by rw [hN']; exact not_inWay_at_nextOpening hb
    have hfN'clear : ¬InWay f N' :=
      clear_after_own_exit hf hP'N' hfP' (by linarith only [hfP'N'])
    have hxN'clear : ¬InWay x N' :=
      clear_after_own_exit hx (lt_trans hJP' hP'N') hxJ (by linarith only [hxJN'])
    rcases step_or_lonely ds N' with hlonelyN' | ⟨u, hu, hwu, hmu⟩
    · exact ⟨N', hP'N', hN'lo, by linarith only [hN'hi], Or.inl hlonelyN'⟩
    · have hub : u ≠ b := by intro he; subst u; exact hbN'clear hwu
      have huf : u ≠ f := by intro he; subst u; exact hfN'clear hwu
      have hux : u ≠ x := by intro he; subst u; exact hxN'clear hwu
      by_cases hu1 : u = 1
      · subst u
        have hN'gt : 7 / 8 < N' := by
          by_contra hle
          exact one_clear_of_closed_first_window (by linarith only [hN'lo])
            (le_of_not_gt hle) hwu
        obtain ⟨_, hopen1⟩ := anchor_one_inWay_and_nextOpening hN'gt hN'hi98
        have hm98 : IsMove ds N' (9 / 8) := by simpa only [hopen1] using hmu
        exact ⟨N', hP'N', hN'lo, by linarith only [hN'hi],
          Or.inr (Or.inr ⟨hN'gt, hN'hi98, hwu, hm98⟩)⟩
      · by_cases huc : u = c
        · subst u
          obtain ⟨M3, hM3⟩ : ∃ M3 : ℝ, M3 = nextOpening c N' := ⟨nextOpening c N', rfl⟩
          have hstep := beyond_w1_c_then_b_step (ds := ds)
            hb hc hf hx hb19 hc19 hcb hfc hxb hcx
            hJP' hP'N'.le hfP' hxJ hfP'N' hxJN' hN'lo hN'hi hwu hM3
          rcases hstep with ⟨hN'M3, hM3lo, hM3hi, _, _, _, hM3res |
              ⟨N3, _, hM3N3, _, _, _, hN3lo, hN3hi, _, _, _, _, hN3res⟩⟩
          · exact ⟨M3, lt_trans hP'N' hN'M3, hM3lo, by linarith only [hM3hi], hM3res⟩
          · exact ⟨N3, lt_trans hP'N' (lt_trans hN'M3 hM3N3), hN3lo, hN3hi, hN3res⟩
        · exact ⟨N', hP'N', hN'lo, by linarith only [hN'hi],
            Or.inr (Or.inl ⟨u, hu, hwu, hmu, hu1, hub, huc, huf, hux⟩)⟩
  · subst t
    obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, M2 = nextOpening c P' := ⟨nextOpening c P', rfl⟩
    have hstep := beyond_w1_c_then_b_step (ds := ds)
      hb hc hf hx hb19 hc19 hcb hfc hxb hcx
      hJP' le_rfl hfP' hxJ (by rw [sub_self, mul_zero]; norm_num) (by linarith only [hxJP'])
      hP'lo (by linarith only [hP'hi]) hwt hM2
    rcases hstep with ⟨hP'M2, hM2lo, hM2hi, _, _, _, hM2res |
        ⟨N2, _, hM2N2, _, _, _, hN2lo, hN2hi, _, _, _, _, hN2res⟩⟩
    · exact ⟨M2, hP'M2, hM2lo, by linarith only [hM2hi], hM2res⟩
    · exact ⟨N2, lt_trans hP'M2 hM2N2, hN2lo, hN2hi, hN2res⟩

#print axioms one_clear_of_closed_first_window
#print axioms anchor_one_inWay_and_nextOpening
#print axioms anchor_one_excludes_fast_selector
#print axioms resolve_four_clear_beyond_w1
#print axioms beyond_w1_c_then_b_step
#print axioms leaf_A1_resolves_beyond_w1
#print axioms leaf_A2_resolves_beyond_w1
#print axioms leaf_A3_resolves_beyond_w1
end N8Review.ZCodeTailKOneActiveBeyondW1Dec4V1
