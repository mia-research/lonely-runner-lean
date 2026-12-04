import ZCodeTailKOneActiveDec4CoreV2
import ZCodeTailKOneActiveDec4CasesV2
import ZCodeTailKOneActiveBeyondW1Dec4V1
import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3
import TailFreshOutsiderRollingDec3EntryV4

set_option maxHeartbeats 800000

/-! Producer/consumer composition connecting the actual `CasesV2` outcomes
(`COnlyKOutcome` leaves A1, A2, A3 and `FOnlyKOutcome`) to the checked
`BeyondW1Dec4V1` endpoint resolutions while carrying EVERY actual `IsMove`
witness along an explicit `ActualMoveChain` from `K` to the terminal instant.
- Every leaf bound (`P < 773/912`, `N' < 785/912`, `P' < 548/627`, own-opening
  phases `f * P = Nf + 1/8`, `x * J = Nx + 1/8`, and accumulated `f`/`x` travel
  bounds) is derived directly from the actual `CasesV2` producer openings
  rather than supplied as a fresh endpoint profile.
- Local endpoint clearance (`¬InWay c M2`, `¬InWay b N2`, ...) is kept
  explicitly distinct from actual cascade traversal (`ActualMoveChain ds K Q`).
- All active-only maxima, ties, and fresh `k + 7/8` re-entries are retained.
- Every branch terminates at an actual `Q ∈ [K, 2357/2508) ⊂ (1/8, 9/8)` in
  `LonelyAt ds Q`, an actual genuine outsider `u ∈ ds \ {1, b, c, f, x}`, or
  an actual anchor-`1` return `IsMove ds Q (9/8)` (later continuation past
  `9/8` explicitly unresolved). -/
namespace N8Review.ZCodeTailKOneActiveComposeDec4V1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailFreshOutsiderRollingDec3EntryV4
open N8Review.TailReturningBRollingDec3EntryV5
open N8Review.ZCodeTailKOneActiveDec4CoreV2
open N8Review.ZCodeTailKOneActiveBeyondW1Dec4V1

/-- Explicit actual cascade traversal: reflexive-transitive closure of `IsMove ds`.
Separates genuine move-by-move reachability from local endpoint clearance. -/
inductive ActualMoveChain (ds : Finset ℝ) : ℝ → ℝ → Prop
  | refl (P : ℝ) : ActualMoveChain ds P P
  | step {P Q R : ℝ} : IsMove ds P Q → ActualMoveChain ds Q R → ActualMoveChain ds P R

/-- One-step actual traversal. -/
theorem actualMoveChain_single {ds : Finset ℝ} {P Q : ℝ}
    (h : IsMove ds P Q) : ActualMoveChain ds P Q :=
  ActualMoveChain.step h (ActualMoveChain.refl Q)

/-- Transitivity of actual cascade traversal (curried induction form). -/
theorem actualMoveChain_trans {ds : Finset ℝ} {P Q R : ℝ}
    (h1 : ActualMoveChain ds P Q) :
    ActualMoveChain ds Q R → ActualMoveChain ds P R := by
  induction h1 with
  | refl _ => exact fun h2 => h2
  | step hm _ ih => exact fun h2 => ActualMoveChain.step hm (ih h2)

/-- Embed any first-window `CasesV2.GenuineOutsiderAt` witness into
`BeyondW1ResolvedAt`. -/
theorem genuineOutsider_to_beyondW1Resolved {ds : Finset ℝ} {b c f x P q : ℝ}
    (h : ZCodeTailKOneActiveDec4CasesV2.GenuineOutsiderAt ds b c f x P q) :
    BeyondW1ResolvedAt ds b c f x P := by
  rcases h with ⟨_, _, hq, hwq, hmq, hq1, hqb, hqc, hqf, hqx⟩
  exact Or.inr (Or.inl ⟨q, hq, hwq, hmq, hq1, hqb, hqc, hqf, hqx⟩)

/-- Carry the source actual move `IsMove ds U (nextOpening c U)` into
`beyond_w1_c_then_b_step`, yielding explicit step-by-step traversal from `U`
through `M = nextOpening c U` and optional `N = nextOpening b M`. -/
theorem beyond_w1_c_then_b_with_source_move
    {ds : Finset ℝ}
    {b c f x J P U : ℝ} {Nf Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hcx : 7 * x < 3 * c)
    (hJP : J < P) (hPU : P ≤ U)
    (hfP : f * P = (Nf : ℝ) + 1 / 8) (hxJ : x * J = (Nx : ℝ) + 1 / 8)
    (hfPU : f * (U - P) < 1 / 28) (hxJU : x * (U - J) < 477 / 924)
    (hUlo : 1 / 8 < U) (hUhi : U < 2225 / 2508)
    (hwcU : InWay c U) (hmUc : IsMove ds U (nextOpening c U)) :
    ∃ M : ℝ, M = nextOpening c U ∧ U < M ∧ IsMove ds U M ∧
      1 / 8 < M ∧ M < 2324 / 2508 ∧
      ¬InWay c M ∧ ¬InWay f M ∧ ¬InWay x M ∧
      ((BeyondW1ResolvedAt ds b c f x M ∧ ActualMoveChain ds U M) ∨
       (∃ N : ℝ, N = nextOpening b M ∧ M < N ∧ InWay b M ∧ IsMove ds M N ∧
          ((1 : ℝ) ∈ ds → M ≤ 7 / 8) ∧
          1 / 8 < N ∧ N < 2357 / 2508 ∧
          ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧
          BeyondW1ResolvedAt ds b c f x N ∧ ActualMoveChain ds U N)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = nextOpening c U := ⟨nextOpening c U, rfl⟩
  have hmUM : IsMove ds U M := by simpa only [← hM] using hmUc
  have hstep := beyond_w1_c_then_b_step (ds := ds)
    hb hc hf hx hb19 hc19 hcb hfc hxb hcx
    hJP hPU hfP hxJ hfPU hxJU hUlo hUhi hwcU hM
  obtain ⟨hUM, hMlo, hMhi, hcM, hfM, hxM, hMres⟩ := hstep
  rcases hMres with hMres | ⟨N, hN, hMN, hwbM, hmMN, hMle78, hNlo, hNhi, hbN, hcN, hfN, hxN, hNres⟩
  · exact ⟨M, hM, hUM, hmUM, hMlo, hMhi, hcM, hfM, hxM,
      Or.inl ⟨hMres, actualMoveChain_single hmUM⟩⟩
  · exact ⟨M, hM, hUM, hmUM, hMlo, hMhi, hcM, hfM, hxM,
      Or.inr ⟨N, hN, hMN, hwbM, hmMN, hMle78, hNlo, hNhi, hbN, hcN, hfN, hxN,
        hNres, ActualMoveChain.step hmUM (actualMoveChain_single hmMN)⟩⟩

/-- Producer-to-consumer composition for Case-A Leaf A1 (`P = nextOpening f M`,
`s = c` selected at `P`). Derives `f * P = Nf + 1/8` and `x * (P - J) < 113/336`
directly from the producer openings, invokes checked `leaf_A1_resolves_beyond_w1`,
and carries the source actual move `IsMove ds P M2` (and `IsMove ds M2 N2`). -/
theorem compose_leaf_A1_with_moves
    {ds : Finset ℝ}
    {b c f x J M P : ℝ} {Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hcx : 7 * x < 3 * c)
    (h12 : 12 * x < 7 * f)
    (hJM : J < M) (hxJ : x * J = (Nx : ℝ) + 1 / 8) (hxJM : x * (M - J) < 4 / 21)
    (hwfM : InWay f M) (hP : P = nextOpening f M)
    (hPlo : 1 / 8 < P) (hPhi : P < 773 / 912)
    (hwcP : InWay c P) (hmPc : IsMove ds P (nextOpening c P)) :
    ∃ M2 : ℝ, M2 = nextOpening c P ∧ P < M2 ∧ IsMove ds P M2 ∧
      1 / 8 < M2 ∧ M2 < 2324 / 2508 ∧
      ¬InWay c M2 ∧ ¬InWay f M2 ∧ ¬InWay x M2 ∧
      ((BeyondW1ResolvedAt ds b c f x M2 ∧ ActualMoveChain ds P M2) ∨
       (∃ N2 : ℝ, N2 = nextOpening b M2 ∧ M2 < N2 ∧ InWay b M2 ∧ IsMove ds M2 N2 ∧
          ((1 : ℝ) ∈ ds → M2 ≤ 7 / 8) ∧
          1 / 8 < N2 ∧ N2 < 2357 / 2508 ∧
          ¬InWay b N2 ∧ ¬InWay c N2 ∧ ¬InWay f N2 ∧ ¬InWay x N2 ∧
          BeyondW1ResolvedAt ds b c f x N2 ∧ ActualMoveChain ds P N2)) := by
  obtain ⟨Nf, hfP, hMP, hfMP⟩ := own_opening_phase hf hwfM hP
  have hxMP : x * (P - M) < 7 / 48 := by
    have h := scaled_gap_mul (a := x) (b := f) (p := 7) (q := 12)
      hMP (by norm_num) (by norm_num) h12 hfMP
    norm_num at h
    exact h
  have hxJP : x * (P - J) < 113 / 336 := by
    have hsum : x * (P - J) = x * (M - J) + x * (P - M) := by ring
    linarith only [hsum, hxJM, hxMP]
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, M2 = nextOpening c P := ⟨nextOpening c P, rfl⟩
  have hmPM2 : IsMove ds P M2 := by simpa only [← hM2] using hmPc
  have hleaf := leaf_A1_resolves_beyond_w1 (ds := ds)
    hb hc hf hx hb19 hc19 hcb hfc hxb hcx
    (lt_trans hJM hMP) hPlo hPhi hfP hxJ hxJP hwcP hM2
  rcases hleaf with ⟨hPM2, hM2lo, hM2hi, hcM2, hfM2, hxM2, hM2res |
      ⟨N2, hN2, hM2N2, hwbM2, hmM2N2, hM2le78, hN2lo, hN2hi, hbN2, hcN2, hfN2, hxN2, hN2res⟩⟩
  · exact ⟨M2, hM2, hPM2, hmPM2, hM2lo, hM2hi, hcM2, hfM2, hxM2,
      Or.inl ⟨hM2res, actualMoveChain_single hmPM2⟩⟩
  · exact ⟨M2, hM2, hPM2, hmPM2, hM2lo, hM2hi, hcM2, hfM2, hxM2,
      Or.inr ⟨N2, hN2, hM2N2, hwbM2, hmM2N2, hM2le78, hN2lo, hN2hi,
        hbN2, hcN2, hfN2, hxN2, hN2res,
        ActualMoveChain.step hmPM2 (actualMoveChain_single hmM2N2)⟩⟩

/-- Producer-to-consumer composition for Case-A Leaf A2 (`N' = nextOpening b P`,
fresh `t = c` selected at `N'`). Derives `f * P = Nf + 1/8`, `f * (N' - P) < 1/28`,
and `x * (N' - J) < 141/336` directly from producer openings, invokes checked
`leaf_A2_resolves_beyond_w1`, and carries `IsMove ds N' M2` (and `IsMove ds M2 N2`). -/
theorem compose_leaf_A2_with_moves
    {ds : Finset ℝ}
    {b c f x J M P N' : ℝ} {Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hcx : 7 * x < 3 * c)
    (h12 : 12 * x < 7 * f)
    (hJM : J < M) (hxJ : x * J = (Nx : ℝ) + 1 / 8) (hxJM : x * (M - J) < 4 / 21)
    (hwfM : InWay f M) (hP : P = nextOpening f M)
    (hwbP : InWay b P) (hN' : N' = nextOpening b P)
    (hN'lo : 1 / 8 < N') (hN'hi : N' < 785 / 912)
    (hwcN' : InWay c N') (hmN'c : IsMove ds N' (nextOpening c N')) :
    ∃ M2 : ℝ, M2 = nextOpening c N' ∧ N' < M2 ∧ IsMove ds N' M2 ∧
      1 / 8 < M2 ∧ M2 < 2324 / 2508 ∧
      ¬InWay c M2 ∧ ¬InWay f M2 ∧ ¬InWay x M2 ∧
      ((BeyondW1ResolvedAt ds b c f x M2 ∧ ActualMoveChain ds N' M2) ∨
       (∃ N2 : ℝ, N2 = nextOpening b M2 ∧ M2 < N2 ∧ InWay b M2 ∧ IsMove ds M2 N2 ∧
          ((1 : ℝ) ∈ ds → M2 ≤ 7 / 8) ∧
          1 / 8 < N2 ∧ N2 < 2357 / 2508 ∧
          ¬InWay b N2 ∧ ¬InWay c N2 ∧ ¬InWay f N2 ∧ ¬InWay x N2 ∧
          BeyondW1ResolvedAt ds b c f x N2 ∧ ActualMoveChain ds N' N2)) := by
  obtain ⟨Nf, hfP, hMP, hfMP⟩ := own_opening_phase hf hwfM hP
  obtain ⟨_, _, hPN', hbPN'⟩ := own_opening_phase hb hwbP hN'
  have hfb1 : 7 * f < 1 * b := by linarith only [hfc, hcb]
  have hxb1 : 3 * x < 1 * b := by linarith only [hxb]
  have hxMP : x * (P - M) < 7 / 48 := by
    have h := scaled_gap_mul (a := x) (b := f) (p := 7) (q := 12)
      hMP (by norm_num) (by norm_num) h12 hfMP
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
    have hsum : x * (N' - J) = x * (M - J) + x * (P - M) + x * (N' - P) := by ring
    linarith only [hsum, hxJM, hxMP, hxPN']
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, M2 = nextOpening c N' := ⟨nextOpening c N', rfl⟩
  have hmN'M2 : IsMove ds N' M2 := by simpa only [← hM2] using hmN'c
  have hleaf := leaf_A2_resolves_beyond_w1 (ds := ds)
    hb hc hf hx hb19 hc19 hcb hfc hxb hcx
    (lt_trans hJM hMP) hPN' hN'lo hN'hi hfP hxJ hfPN' hxJN' hwcN' hM2
  rcases hleaf with ⟨hN'M2, hM2lo, hM2hi, hcM2, hfM2, hxM2, hM2res |
      ⟨N2, hN2, hM2N2, hwbM2, hmM2N2, hM2le78, hN2lo, hN2hi, hbN2, hcN2, hfN2, hxN2, hN2res⟩⟩
  · exact ⟨M2, hM2, hN'M2, hmN'M2, hM2lo, hM2hi, hcM2, hfM2, hxM2,
      Or.inl ⟨hM2res, actualMoveChain_single hmN'M2⟩⟩
  · exact ⟨M2, hM2, hN'M2, hmN'M2, hM2lo, hM2hi, hcM2, hfM2, hxM2,
      Or.inr ⟨N2, hN2, hM2N2, hwbM2, hmM2N2, hM2le78, hN2lo, hN2hi,
        hbN2, hcN2, hfN2, hxN2, hN2res,
        ActualMoveChain.step hmN'M2 (actualMoveChain_single hmM2N2)⟩⟩

/-- Producer-to-consumer composition for Case-A Leaf A3 (`P' = nextOpening f N`,
`t = b` or `t = c` selected at `P'`). Derives `f * P' = Nf + 1/8` and
`x * (P' - J) < 100/231` directly from producer openings, consumes and carries
the source move `hmt : IsMove ds P' (nextOpening t P')` plus every subsequent
`IsMove` step (`P' → M2 → N2` for `t = c`, or `P' → N' → M3 → N3` for `t = b`
with honest fresh `c` re-entry handled by the `c → b` continuation). -/
theorem compose_leaf_A3_with_moves
    {ds : Finset ℝ}
    {b c f x J M N P' t : ℝ} {Nx : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hcx : 7 * x < 3 * c)
    (h11 : 11 * x < 7 * f)
    (hJM : J < M) (hxJ : x * J = (Nx : ℝ) + 1 / 8) (hxJM : x * (M - J) < 4 / 21)
    (hwbM : InWay b M) (hN : N = nextOpening b M)
    (hwfN : InWay f N) (hP' : P' = nextOpening f N)
    (hP'lo : 1 / 8 < P') (hP'hi : P' < 548 / 627)
    (hwt : InWay t P') (hmt : IsMove ds P' (nextOpening t P'))
    (htbc : t = b ∨ t = c) :
    ∃ Q : ℝ, P' < Q ∧ 1 / 8 < Q ∧ Q < 2357 / 2508 ∧
      ActualMoveChain ds P' Q ∧ BeyondW1ResolvedAt ds b c f x Q := by
  obtain ⟨_, _, hMN, hbMN⟩ := own_opening_phase hb hwbM hN
  obtain ⟨Nf, hfP', hNP', hfNP'⟩ := own_opening_phase hf hwfN hP'
  have hfb1 : 7 * f < 1 * b := by linarith only [hfc, hcb]
  have hxb1 : 3 * x < 1 * b := by linarith only [hxb]
  have hxMN : x * (N - M) < 1 / 12 := by
    have h := scaled_gap_mul (a := x) (b := b) (p := 1) (q := 3)
      hMN (by norm_num) (by norm_num) hxb1 hbMN
    norm_num at h
    exact h
  have hxNP' : x * (P' - N) < 7 / 44 := by
    have h := scaled_gap_mul (a := x) (b := f) (p := 7) (q := 11)
      hNP' (by norm_num) (by norm_num) h11 hfNP'
    norm_num at h
    exact h
  have hJP' : J < P' := lt_trans hJM (lt_trans hMN hNP')
  have hxJP' : x * (P' - J) < 100 / 231 := by
    have hsum : x * (P' - J) = x * (M - J) + x * (N - M) + x * (P' - N) := by ring
    linarith only [hsum, hxJM, hxMN, hxNP']
  rcases htbc with htb | htc
  · subst t
    obtain ⟨N', hN'⟩ : ∃ N' : ℝ, N' = nextOpening b P' := ⟨nextOpening b P', rfl⟩
    have hmP'N' : IsMove ds P' N' := by simpa only [← hN'] using hmt
    obtain ⟨_, _, hP'N', hbP'N'⟩ := own_opening_phase hb hwt hN'
    have hP'N'time : N' - P' < 1 / 76 := by
      have h := time_gap_of_speed_lb (by norm_num : (0 : ℝ) < 19) hP'N' hb19 hbP'N'
      norm_num at h
      exact h
    have hN'lo : 1 / 8 < N' := lt_trans hP'lo hP'N'
    have hN'hi : N' < 2225 / 2508 := by linarith only [hP'hi, hP'N'time]
    have hN'hi98 : N' < 9 / 8 := by linarith only [hN'hi]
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
    · exact ⟨N', hP'N', hN'lo, by linarith only [hN'hi],
        actualMoveChain_single hmP'N', Or.inl hlonelyN'⟩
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
          actualMoveChain_single hmP'N', Or.inr (Or.inr ⟨hN'gt, hN'hi98, hwu, hm98⟩)⟩
      · by_cases huc : u = c
        · subst u
          have hstep := beyond_w1_c_then_b_with_source_move (ds := ds)
            hb hc hf hx hb19 hc19 hcb hfc hxb hcx
            hJP' hP'N'.le hfP' hxJ hfP'N' hxJN' hN'lo hN'hi hwu hmu
          rcases hstep with ⟨M3, _, hN'M3, _, hM3lo, hM3hi, _, _, _,
              ⟨hM3res, hchainM3⟩ | ⟨N3, _, hM3N3, _, _, _, hN3lo, hN3hi, _, _, _, _, hN3res, hchainN3⟩⟩
          · exact ⟨M3, lt_trans hP'N' hN'M3, hM3lo, by linarith only [hM3hi],
              ActualMoveChain.step hmP'N' hchainM3, hM3res⟩
          · exact ⟨N3, lt_trans hP'N' (lt_trans hN'M3 hM3N3), hN3lo, hN3hi,
              ActualMoveChain.step hmP'N' hchainN3, hN3res⟩
        · exact ⟨N', hP'N', hN'lo, by linarith only [hN'hi],
            actualMoveChain_single hmP'N',
            Or.inr (Or.inl ⟨u, hu, hwu, hmu, hu1, hub, huc, huf, hux⟩)⟩
  · subst t
    have hstep := beyond_w1_c_then_b_with_source_move (ds := ds)
      hb hc hf hx hb19 hc19 hcb hfc hxb hcx
      hJP' le_rfl hfP' hxJ (by rw [sub_self, mul_zero]; norm_num) (by linarith only [hxJP'])
      hP'lo (by linarith only [hP'hi]) hwt hmt
    rcases hstep with ⟨M2, _, hP'M2, _, hM2lo, hM2hi, _, _, _,
        ⟨hM2res, hchainM2⟩ | ⟨N2, _, hM2N2, _, _, _, hN2lo, hN2hi, _, _, _, _, hN2res, hchainN2⟩⟩
    · exact ⟨M2, hP'M2, hM2lo, by linarith only [hM2hi], hchainM2, hM2res⟩
    · exact ⟨N2, lt_trans hP'M2 hM2N2, hN2lo, hN2hi, hchainN2, hN2res⟩

/-- Main `CasesV2.COnlyKOutcome` consumer theorem: consumes the exact `CasesV2`
producer output together with the source actual `IsMove` at `K`, derives every
leaf bound from the actual `H → J(x) → K(b)` and `CasesV2` openings, composes
Leaves A1, A2, and A3 with `BeyondW1Dec4V1`, and produces an explicit
`ActualMoveChain ds K Q` (`K ≤ Q < 2357/2508 < 9/8`) terminating in `LonelyAt`,
an actual genuine outsider outside `{1, b, c, f, x}`, or an actual anchor-`1`
return `IsMove ds Q (9/8)`. -/
theorem c_only_outcome_composes_beyond_w1
    {ds : Finset ℝ}
    {b c f x H J K r : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hx : 0 < x)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c)
    (hcb : 3 * c < b) (hfc : 7 * f < 3 * c) (hxb : 3 * x < b) (hcx : 7 * x < 3 * c)
    (hwxH : InWay x H) (hJ : J = nextOpening x H)
    (hwBJ : InWay b J) (hK : K = nextOpening b J)
    (hcK : InWay c K) (hmK : IsMove ds K (nextOpening r K))
    (hC : ZCodeTailKOneActiveDec4CasesV2.COnlyKOutcome ds b c f x K r) :
    ∃ Q : ℝ, K ≤ Q ∧ 1 / 8 < Q ∧ Q < 2357 / 2508 ∧
      ActualMoveChain ds K Q ∧ BeyondW1ResolvedAt ds b c f x Q := by
  rcases hC with hKout | ⟨hrc, M, hM, hKM, hMlo, hMhi, _, _, _, _, hMbranch⟩
  · exact ⟨K, le_rfl, hKout.1, by linarith only [hKout.2.1],
      ActualMoveChain.refl K, genuineOutsider_to_beyondW1Resolved hKout⟩
  · subst r
    have hmKM : IsMove ds K M := by simpa only [← hM] using hmK
    obtain ⟨Nx, hxJ, _, _⟩ := own_opening_phase hx hwxH hJ
    obtain ⟨_, _, hJK, hbJK⟩ := own_opening_phase hb hwBJ hK
    obtain ⟨_, _, _, hcKM⟩ := own_opening_phase hc hcK hM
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
    have hJM : J < M := lt_trans hJK hKM
    have hxJM : x * (M - J) < 4 / 21 := by
      have hsum : x * (M - J) = x * (K - J) + x * (M - K) := by ring
      linarith only [hsum, hxJK, hxKM]
    rcases hMbranch with ⟨q, hqM⟩ |
        ⟨N, hN, hMN, hwbM, hmMN, hNlo, hNhi, _, _, _, _, _, hNbranch⟩ |
        ⟨hwfM, _, h12, P, hP, hMP, hmMP, hPlo, hPhi, _, _, _, _, hPbranch⟩
    · exact ⟨M, hKM.le, hMlo, by linarith only [hMhi],
        actualMoveChain_single hmKM, genuineOutsider_to_beyondW1Resolved hqM⟩
    · rcases hNbranch with ⟨s, hsN⟩ |
          ⟨_, hwfN, _, h11, P', t, hP', hNP', hmNP', hP'lo, hP'hi, _, _, _, _,
            _, hwt, hmt, htres⟩
      · exact ⟨N, (lt_trans hKM hMN).le, hNlo, by linarith only [hNhi],
          ActualMoveChain.step hmKM (actualMoveChain_single hmMN),
          genuineOutsider_to_beyondW1Resolved hsN⟩
      · rcases htres with htout | htb | ⟨htc, _⟩
        · exact ⟨P', (lt_trans hKM (lt_trans hMN hNP')).le, hP'lo, by linarith only [hP'hi],
            ActualMoveChain.step hmKM (ActualMoveChain.step hmMN (actualMoveChain_single hmNP')),
            genuineOutsider_to_beyondW1Resolved htout⟩
        · obtain ⟨Q, hP'Q, hQlo, hQhi, hchainP'Q, hQres⟩ :=
            compose_leaf_A3_with_moves hb hc hf hx hb19 hc19 hcb hfc hxb hcx
              h11 hJM hxJ hxJM hwbM hN hwfN hP' hP'lo hP'hi hwt hmt (Or.inl htb)
          exact ⟨Q, (lt_trans hKM (lt_trans hMN (lt_trans hNP' hP'Q))).le, hQlo, hQhi,
            ActualMoveChain.step hmKM
              (ActualMoveChain.step hmMN (ActualMoveChain.step hmNP' hchainP'Q)),
            hQres⟩
        · obtain ⟨Q, hP'Q, hQlo, hQhi, hchainP'Q, hQres⟩ :=
            compose_leaf_A3_with_moves hb hc hf hx hb19 hc19 hcb hfc hxb hcx
              h11 hJM hxJ hxJM hwbM hN hwfN hP' hP'lo hP'hi hwt hmt (Or.inr htc)
          exact ⟨Q, (lt_trans hKM (lt_trans hMN (lt_trans hNP' hP'Q))).le, hQlo, hQhi,
            ActualMoveChain.step hmKM
              (ActualMoveChain.step hmMN (ActualMoveChain.step hmNP' hchainP'Q)),
            hQres⟩
    · rcases hPbranch with ⟨s, hsP⟩ |
          ⟨hwcP, hmPc, _⟩ |
          ⟨N', hN', hPN', hwbP, hmPN', hN'lo, hN'hi, _, _, _, _, _, hN'branch⟩
      · exact ⟨P, (lt_trans hKM hMP).le, hPlo, by linarith only [hPhi],
          ActualMoveChain.step hmKM (actualMoveChain_single hmMP),
          genuineOutsider_to_beyondW1Resolved hsP⟩
      · obtain ⟨M2, _, hPM2, _, hM2lo, hM2hi, _, _, _,
            ⟨hM2res, hchainM2⟩ | ⟨N2, _, hM2N2, _, _, _, hN2lo, hN2hi, _, _, _, _, hN2res, hchainN2⟩⟩ :=
          compose_leaf_A1_with_moves hb hc hf hx hb19 hc19 hcb hfc hxb hcx
            h12 hJM hxJ hxJM hwfM hP hPlo hPhi hwcP hmPc
        · exact ⟨M2, (lt_trans hKM (lt_trans hMP hPM2)).le, hM2lo, by linarith only [hM2hi],
            ActualMoveChain.step hmKM (ActualMoveChain.step hmMP hchainM2), hM2res⟩
        · exact ⟨N2, (lt_trans hKM (lt_trans hMP (lt_trans hPM2 hM2N2))).le, hN2lo, hN2hi,
            ActualMoveChain.step hmKM (ActualMoveChain.step hmMP hchainN2), hN2res⟩
      · rcases hN'branch with ⟨t, htN'⟩ | ⟨_, hwcN', _, _, hmN'c⟩
        · exact ⟨N', (lt_trans hKM (lt_trans hMP hPN')).le, hN'lo, by linarith only [hN'hi],
            ActualMoveChain.step hmKM (ActualMoveChain.step hmMP (actualMoveChain_single hmPN')),
            genuineOutsider_to_beyondW1Resolved htN'⟩
        · obtain ⟨M2, _, hN'M2, _, hM2lo, hM2hi, _, _, _,
              ⟨hM2res, hchainM2⟩ | ⟨N2, _, hM2N2, _, _, _, hN2lo, hN2hi, _, _, _, _, hN2res, hchainN2⟩⟩ :=
            compose_leaf_A2_with_moves hb hc hf hx hb19 hc19 hcb hfc hxb hcx
              h12 hJM hxJ hxJM hwfM hP hwbP hN' hN'lo hN'hi hwcN' hmN'c
          · exact ⟨M2, (lt_trans hKM (lt_trans hMP (lt_trans hPN' hN'M2))).le, hM2lo,
              by linarith only [hM2hi],
              ActualMoveChain.step hmKM
                (ActualMoveChain.step hmMP (ActualMoveChain.step hmPN' hchainM2)),
              hM2res⟩
          · exact ⟨N2, (lt_trans hKM (lt_trans hMP (lt_trans hPN' (lt_trans hN'M2 hM2N2)))).le,
              hN2lo, hN2hi,
              ActualMoveChain.step hmKM
                (ActualMoveChain.step hmMP (ActualMoveChain.step hmPN' hchainN2)),
              hN2res⟩

/-- Step-carrying traversal extraction for `CasesV2.FOnlyKOutcome`: carries every
`IsMove` edge from `K` to the resulting genuine outsider strictly inside `(1/8, 7/8)`. -/
theorem f_only_outcome_yields_actual_traversal
    {ds : Finset ℝ} {b c f x K r : ℝ}
    (hmK : IsMove ds K (nextOpening r K))
    (hF : ZCodeTailKOneActiveDec4CasesV2.FOnlyKOutcome ds b c f x K r) :
    ∃ Q u : ℝ, K ≤ Q ∧ 1 / 8 < Q ∧ Q < 7 / 8 ∧
      ActualMoveChain ds K Q ∧
      ZCodeTailKOneActiveDec4CasesV2.GenuineOutsiderAt ds b c f x Q u := by
  rcases hF with hKout | ⟨hrf, L, hL, hKL, hLlo, hLhi, _, _, _, hLbranch⟩
  · exact ⟨K, r, le_rfl, hKout.1, hKout.2.1, ActualMoveChain.refl K, hKout⟩
  · subst r
    have hmKL : IsMove ds K L := by simpa only [← hL] using hmK
    rcases hLbranch with ⟨q, hqL⟩ |
        ⟨M, _, hLM, _, hmLM, hMlo, hMhi, _, _, _, _, hMbranch⟩ |
        ⟨N, _, hLN, _, hmLN, hNlo, hNhi, _, _, _, _, _, hNbranch⟩
    · exact ⟨L, q, hKL.le, hLlo, by linarith only [hLhi], actualMoveChain_single hmKL, hqL⟩
    · rcases hMbranch with ⟨s, hsM⟩ | ⟨N, t, _, hMN, _, hmMN, hNlo, hNhi, _, _, _, _, _, htN⟩
      · exact ⟨M, s, (lt_trans hKL hLM).le, hMlo, by linarith only [hMhi],
          ActualMoveChain.step hmKL (actualMoveChain_single hmLM), hsM⟩
      · exact ⟨N, t, (lt_trans hKL (lt_trans hLM hMN)).le, hNlo, by linarith only [hNhi],
          ActualMoveChain.step hmKL (ActualMoveChain.step hmLM (actualMoveChain_single hmMN)), htN⟩
    · rcases hNbranch with ⟨s, hsN⟩ |
          ⟨_, _, _, M2, _, hNM2, hmNM2, hM2lo, hM2hi, _, _, _, _, hM2branch⟩
      · exact ⟨N, s, (lt_trans hKL hLN).le, hNlo, by linarith only [hNhi],
          ActualMoveChain.step hmKL (actualMoveChain_single hmLN), hsN⟩
      · rcases hM2branch with ⟨t, htM2⟩ |
            ⟨N2, u, _, hM2N2, _, hmM2N2, hN2lo, hN2hi, _, _, _, _, _, huN2⟩
        · exact ⟨M2, t, (lt_trans hKL (lt_trans hLN hNM2)).le, hM2lo, by linarith only [hM2hi],
            ActualMoveChain.step hmKL (ActualMoveChain.step hmLN (actualMoveChain_single hmNM2)),
            htM2⟩
        · exact ⟨N2, u, (lt_trans hKL (lt_trans hLN (lt_trans hNM2 hM2N2))).le,
            hN2lo, by linarith only [hN2hi],
            ActualMoveChain.step hmKL (ActualMoveChain.step hmLN
              (ActualMoveChain.step hmNM2 (actualMoveChain_single hmM2N2))), huN2⟩

/-- Full raw-prefix composed join for both one-active-at-`K` branches:
starts from the exact raw `B…H → J(x) → K(b)` prefix of
`TailReturningBRollingDec3EntryV5.actual_prefix_qb_resolves_at_K`, produces the
same `q, K, r` witnesses, and composes:
- `InWay c K ∧ ¬InWay f K` through `CasesV2.c_only_active_K_continues` +
  `BeyondW1Dec4V1` into an explicit `ActualMoveChain ds K Q` (`Q < 2357/2508`)
  ending in `LonelyAt`, genuine outsider, or anchor-`1` return `IsMove ds Q (9/8)`;
- `¬InWay c K ∧ InWay f K` through `CasesV2.f_only_active_K_forces_outsider`
  into an explicit `ActualMoveChain ds K Q` (`Q < 7/8`) ending in a genuine
  outsider outside `{1, b, c, f, x}`. -/
theorem actual_prefix_one_active_K_composed_join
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
        (¬InWay c K ∨ FreshEntryFace c J K) ∧
        (¬InWay f K ∨ FreshEntryFace f J K) ∧
        ∃ r ∈ ds, InWay r K ∧ IsMove ds K (nextOpening r K) ∧
          (InWay c K → ¬InWay f K →
            ¬InWay c H ∧ 7 * x < 3 * c ∧
            nextOpening c K ≤ nextOpening r K ∧
            ZCodeTailKOneActiveDec4CasesV2.COnlyKOutcome ds b c f x K r ∧
            ∃ Q : ℝ, K ≤ Q ∧ 1 / 8 < Q ∧ Q < 2357 / 2508 ∧
              ActualMoveChain ds K Q ∧ BeyondW1ResolvedAt ds b c f x Q) ∧
          (¬InWay c K → InWay f K →
            ¬InWay f H ∧ 15 * x < 7 * f ∧ 5 * x < c ∧
            nextOpening f K ≤ nextOpening r K ∧
            ZCodeTailKOneActiveDec4CasesV2.FOnlyKOutcome ds b c f x K r ∧
            ∃ Q u : ℝ, K ≤ Q ∧ 1 / 8 < Q ∧ Q < 7 / 8 ∧
              ActualMoveChain ds K Q ∧
              ZCodeTailKOneActiveDec4CasesV2.GenuineOutsiderAt ds b c f x Q u)) := by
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
    hcprofile, hfprofile, r, hr, hwr, hmK, _⟩
  refine ⟨K, hK, hKlo, hKhi, hbclear, hxclear, h1clear, hcprofile, hfprofile,
    r, hr, hwr, hmK, ?_, ?_⟩
  · intro hcK hfclearK
    have hsepC := actual_history_c_active_K_separates_x hb hc hx hcb
      hwcF hG hwBG hH hwxH hJ hwBJ hK hcK
    have hcontC := ZCodeTailKOneActiveDec4CasesV2.c_only_active_K_continues
      hno hmin hbmem hcmem hfmem hxmem
      hb19 hc19 hcb hratios.1 hlate.1 hsepC.2 hHlo hHhi
      hwfD hE hwbE hF hwcF hG hwBG hH hwxH hJ hwBJ hK
      hbclear hxclear h1clear hcK hfclearK hr hwr hmK
    have hcompC := c_only_outcome_composes_beyond_w1
      hb hc hf hx hb19 hc19 hcb hratios.1 hlate.1 hsepC.2
      hwxH hJ hwBJ hK hcK hmK hcontC.2
    exact ⟨hsepC.1, hsepC.2, hcontC.1, hcontC.2, hcompC⟩
  · intro hcclearK hfK
    have hsepF := actual_history_f_active_K_separates_x hb hc hf hx hcb hratios.1
      hwfD hE hwbE hF hwcF hG hwBG hH hwxH hJ hwBJ hK hfK
    have hcontF := ZCodeTailKOneActiveDec4CasesV2.f_only_active_K_forces_outsider
      hno hmin hbmem hcmem hfmem hxmem
      hb19 hc19 hcb hratios.1 hlate.1 hsepF.2.1 hsepF.2.2 hHlo hHhi
      hwxH hJ hwBJ hK hbclear hxclear h1clear hcclearK hfK hr hwr hmK
    have htravF := f_only_outcome_yields_actual_traversal hmK hcontF.2
    exact ⟨hsepF.1, hsepF.2.1, hsepF.2.2, hcontF.1, hcontF.2, htravF⟩

/-- Normalized-image adapter connecting `g : Fin 7 → ℝ` (`g 0 = 1`, `Monotone g`,
`¬SavedBandClearPoint g`) directly into `actual_prefix_one_active_K_composed_join`. -/
theorem normalized_prefix_one_active_K_composed_join
    (g : Fin 7 → ℝ) (pin : g 0 = 1) (ordered : Monotone g)
    (noBand : ¬SavedBandClearPoint g)
    {b c f x B C D E F G H J : ℝ}
    (hbmem : b ∈ Finset.univ.image g) (hcmem : c ∈ Finset.univ.image g)
    (hfmem : f ∈ Finset.univ.image g) (hxmem : x ∈ Finset.univ.image g)
    (hxb : x ≠ b) (hxc : x ≠ c) (hxf : x ≠ f) (hx1 : x ≠ 1)
    (hb19 : 19 < b) (hc19 : 19 / 3 < c) (hcb : 3 * c < b)
    (hElo : 1 / 8 < E) (hEhi : E < 1 / 3)
    (hwbT : InWay b (1 / 8)) (hB : B = nextOpening b (1 / 8))
    (hmTB : IsMove (Finset.univ.image g) (1 / 8) B)
    (hwcB : InWay c B) (hC : C = nextOpening c B)
    (hwbC : InWay b C) (hmBC : IsMove (Finset.univ.image g) B C)
    (hD : D = nextOpening b C)
    (hwfD : InWay f D) (hE : E = nextOpening f D)
    (hmDE : IsMove (Finset.univ.image g) D E)
    (hwbE : InWay b E) (hF : F = nextOpening b E)
    (hmEF : IsMove (Finset.univ.image g) E F)
    (hwcF : InWay c F)
    (hfreshC : ¬InWay f (nextOpening c (nextOpening b (1 / 8))))
    (hclearcE : ¬InWay c E)
    (hG : G = nextOpening c F) (hmFG : IsMove (Finset.univ.image g) F G)
    (hwBG : InWay b G) (hH : H = nextOpening b G)
    (hmGH : IsMove (Finset.univ.image g) G H)
    (hwxH : InWay x H) (hJ : J = nextOpening x H)
    (hmHJ : IsMove (Finset.univ.image g) H J)
    (hwBJ : InWay b J) :
    let ds := Finset.univ.image g
    ∃ q ∈ ds, q ≠ x ∧ q ≠ 1 ∧ InWay q J ∧
      IsMove ds J (nextOpening q J) ∧ nextOpening b J ≤ nextOpening q J ∧
      (q = b → ∃ K : ℝ, K = nextOpening b J ∧
        1 / 8 < K ∧ K < 7 / 8 ∧ ¬InWay b K ∧ ¬InWay x K ∧ ¬InWay 1 K ∧
        (¬InWay c K ∨ FreshEntryFace c J K) ∧
        (¬InWay f K ∨ FreshEntryFace f J K) ∧
        ∃ r ∈ ds, InWay r K ∧ IsMove ds K (nextOpening r K) ∧
          (InWay c K → ¬InWay f K →
            ¬InWay c H ∧ 7 * x < 3 * c ∧
            nextOpening c K ≤ nextOpening r K ∧
            ZCodeTailKOneActiveDec4CasesV2.COnlyKOutcome ds b c f x K r ∧
            ∃ Q : ℝ, K ≤ Q ∧ 1 / 8 < Q ∧ Q < 2357 / 2508 ∧
              ActualMoveChain ds K Q ∧ BeyondW1ResolvedAt ds b c f x Q) ∧
          (¬InWay c K → InWay f K →
            ¬InWay f H ∧ 15 * x < 7 * f ∧ 5 * x < c ∧
            nextOpening f K ≤ nextOpening r K ∧
            ZCodeTailKOneActiveDec4CasesV2.FOnlyKOutcome ds b c f x K r ∧
            ∃ Q u : ℝ, K ≤ Q ∧ 1 / 8 < Q ∧ Q < 7 / 8 ∧
              ActualMoveChain ds K Q ∧
              ZCodeTailKOneActiveDec4CasesV2.GenuineOutsiderAt ds b c f x Q u)) := by
  have hno := saved_noBand_supplies_first_clear_exclusion g noBand
  have hmin : ∀ u : ℝ, u ∈ Finset.univ.image g → (1 : ℝ) ≤ u := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    simpa only [pin] using ordered (Fin.zero_le i)
  exact actual_prefix_one_active_K_composed_join hno hmin
    hbmem hcmem hfmem hxmem hxb hxc hxf hx1 hb19 hc19 hcb hElo hEhi
    hwbT hB hmTB hwcB hC hwbC hmBC hD hwfD hE hmDE hwbE hF hmEF
    hwcF hfreshC hclearcE hG hmFG hwBG hH hmGH hwxH hJ hmHJ hwBJ

#print axioms actualMoveChain_single
#print axioms actualMoveChain_trans
#print axioms genuineOutsider_to_beyondW1Resolved
#print axioms beyond_w1_c_then_b_with_source_move
#print axioms compose_leaf_A1_with_moves
#print axioms compose_leaf_A2_with_moves
#print axioms compose_leaf_A3_with_moves
#print axioms c_only_outcome_composes_beyond_w1
#print axioms f_only_outcome_yields_actual_traversal
#print axioms actual_prefix_one_active_K_composed_join
#print axioms normalized_prefix_one_active_K_composed_join
end N8Review.ZCodeTailKOneActiveComposeDec4V1
