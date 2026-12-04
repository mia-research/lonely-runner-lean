import ZCodeTailKAnchorAfterDec4V3

/-! Rules: 1,7,8,9,13,15,16,17,18,22.
Whole-family applicability bridge only: derives a first crossing of 9/8 by the
actual canonical cascade, then compares its actual continuation with the paid
shifted anchor handovers. It does not claim a lonely point or tail completion.
The only finite counting use is tagged at the bounded-first-crossing argument.
-/

namespace N8Review.ComparableTailAnchorCrossingV4
open Fresh Fresh.Cascade
open N8Review.ComparableTailFirstMoves
open N8Review.ZCodeTailKOneActiveDec4CoreV2
open N8Review.ZCodeTailKAnchorAfterDec4V3

/-- An actual move whose target stays below `B` is a member of the finite
opening set up to `B`; unlike `isMove_mem_openings`, this needs no supplied
lonely point. -/
private theorem move_mem_openings_bounded {ds : Finset ℝ}
    (hpos : ∀ d ∈ ds, 0 < d) {t t' B : ℝ} (ht : 0 < t)
    (htB : t ≤ B) (ht'B : t' ≤ B) (hm : IsMove ds t t') :
    t' = t ∨ t' ∈ openingsUpTo ds B := by
  rcases hm with ⟨_, rfl⟩ | ⟨d, hd, hw, rfl, hmax⟩
  · exact Or.inl rfl
  · have hdpos := hpos d hd
    have hgt := lt_nextOpening hdpos hw
    obtain ⟨k, hk⟩ := exists_near_int hw
    have hle := ht'B
    rw [nextOpening_eq hk] at hle hgt ⊢
    have hnum : 0 < (k : ℝ) + 1 / 8 := by
      exact (div_pos_iff_of_pos_right hdpos).mp (lt_trans ht hgt)
    have hk0 : (0 : ℤ) ≤ k := by
      by_contra hn
      have hkneg : k ≤ -1 := by omega
      have hknegR : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
      linarith
    have hkupper : (k : ℝ) ≤ d * B := by
      rw [div_le_iff₀ hdpos] at hle
      linarith
    have hkc : k ≤ ⌈d * B⌉ := by
      have hceil := Int.le_ceil (d * B)
      exact_mod_cast le_trans hkupper hceil
    unfold openingsUpTo
    exact Or.inr (Finset.mem_biUnion.mpr ⟨d, hd,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk0, hkc⟩, rfl⟩⟩)

#print axioms move_mem_openings_bounded

/-- The canonical step is monotone in its starting time, for positive readers.
The proof compares the previous active reader's opening; if the later time is
still before it, that reader remains active and its later opening cannot be
before the old clear endpoint. -/
theorem step_monotone {ds : Finset ℝ} (hpos : ∀ d ∈ ds, 0 < d)
    {s t : ℝ} (hst : s ≤ t) : step ds s ≤ step ds t := by
  rcases isMove_step ds s with hfix | ⟨d, hd, hw, hstep, hmax⟩
  · calc
      step ds s = s := hfix.2
      _ ≤ t := hst
      _ ≤ step ds t := le_of_isMove hpos (isMove_step ds t)
  · by_cases hout : step ds s ≤ t
    · exact le_trans hout (le_of_isMove hpos (isMove_step ds t))
    · have hts : t < step ds s := lt_of_not_ge hout
      have htsOpen : t < nextOpening d s := by rw [← hstep]; exact hts
      have hwt : InWay d t := inWay_until_opening (hpos d hd) hw hst htsOpen
      have hclear : ¬InWay d (nextOpening d s) := not_inWay_at_nextOpening (hpos d hd)
      have hopen : nextOpening d s ≤ nextOpening d t := by
        by_contra hn
        have hlt : nextOpening d t < nextOpening d s := lt_of_not_ge hn
        have hnewExit : s ≤ nextOpening d t :=
          le_trans hst (le_of_lt (lt_nextOpening (hpos d hd) hwt))
        have hactiveAtNewExit := inWay_until_opening (hpos d hd) hw hnewExit hlt
        exact (not_inWay_at_nextOpening (hpos d hd)) hactiveAtNewExit
      have hmaxLater : nextOpening d t ≤ step ds t := by
        rcases isMove_step ds t with hno | ⟨e, he, hwe, heq, hmax'⟩
        · exact (hno.1 d hd hwt).elim
        · exact hmax' d hd hwt
      calc
        step ds s = nextOpening d s := hstep
        _ ≤ nextOpening d t := hopen
        _ ≤ step ds t := hmaxLater

#print axioms step_monotone

private theorem cascadeSeq_succ (ds : Finset ℝ) (t : ℝ) (n : ℕ) :
    cascadeSeq ds t (n + 1) = step ds (cascadeSeq ds t n) := by
  exact isMove_unique (cascadeSeq_isMove ds t n) (isMove_step ds (cascadeSeq ds t n))

#print axioms cascadeSeq_succ

private theorem no_lonely_before_anchor (g : Fin 7 → ℝ)
    (pin : g 0 = 1) (noBand : ¬SavedBandClearPoint g) :
    ∀ T : ℝ, 1 / 8 ≤ T → T < 9 / 8 → ¬LonelyAt (Finset.univ.image g) T := by
  have hfirst := saved_noBand_supplies_first_clear_exclusion g noBand
  intro T hTlo hThi hlonely
  let R := 8 * T
  have hRlo : 1 ≤ R := by dsimp [R]; linarith
  have hRhi : R < 9 := by dsimp [R]; linarith
  by_cases hR7 : R ≤ 7
  · have h := hfirst R hRlo hR7
    apply h
    simpa [R, mul_div_cancel_left₀ T (by norm_num : (8 : ℝ) ≠ 0)] using hlonely
  · have hR7' : 7 < R := lt_of_not_ge hR7
    have hanchor : (1 : ℝ) ∈ Finset.univ.image g := by
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, pin⟩
    have hphase : |(1 : ℝ) * T - 1| < 1 / 8 := by
      have hlow : 7 / 8 < T := by dsimp [R] at hR7'; linarith
      have hhigh : T < 9 / 8 := by dsimp [R] at hRhi; linarith
      rw [abs_lt]
      constructor <;> linarith
    have hphase' : |(1 : ℝ) * T - (1 : ℤ)| < 1 / 8 := by simpa using hphase
    have hway : InWay (1 : ℝ) T :=
      lt_of_le_of_lt (Fresh.Cascade.distInt_le ((1 : ℝ) * T) 1) hphase'
    exact (not_inWay_iff.mpr (hlonely 1 hanchor)) hway

#print axioms no_lonely_before_anchor

/-- If no lonely point occurs before 9/8, the actual canonical cascade has a
first step crossing 9/8. The finite-opening argument is only for this bounded
first-crossing claim. [PROVISIONAL: counting tool] -/
private theorem first_crossing_of_no_lonely {ds : Finset ℝ}
    (hpos : ∀ d ∈ ds, 0 < d)
    (hno : ∀ T : ℝ, 1 / 8 ≤ T → T < 9 / 8 → ¬LonelyAt ds T) :
    ∃ n : ℕ, cascadeSeq ds (1 / 8) n < 9 / 8 ∧
      9 / 8 ≤ cascadeSeq ds (1 / 8) (n + 1) := by
  classical
  let seq : ℕ → ℝ := cascadeSeq ds (1 / 8)
  have hmv : ∀ n, IsMove ds (seq n) (seq (n + 1)) := by
    intro n
    simpa [seq] using cascadeSeq_isMove ds (1 / 8) n
  have hstart : ∀ n, 1 / 8 ≤ seq n := by
    have h := start_le_seq hpos hmv
    simpa [seq, cascadeSeq_zero] using h
  have hhit : ∃ n, 9 / 8 ≤ seq n := by
    by_contra hnever
    have hbelow : ∀ n, seq n < 9 / 8 := by
      intro n
      apply lt_of_not_ge
      intro hge
      exact hnever ⟨n, hge⟩
    have hnotlonely : ∀ n, ¬LonelyAt ds (seq n) := by
      intro n
      exact hno (seq n) (hstart n) (hbelow n)
    have hmem : ∀ n, seq n ∈ insert (1 / 8 : ℝ) (openingsUpTo ds (9 / 8)) := by
      intro n
      induction n with
      | zero =>
        change (1 / 8 : ℝ) ∈ insert (1 / 8 : ℝ) (openingsUpTo ds (9 / 8))
        exact Finset.mem_insert_self _ _
      | succ n ih =>
        have hstep := move_mem_openings_bounded hpos (by linarith [hstart n]) (le_of_lt (hbelow n))
          (le_of_lt (hbelow (n + 1))) (hmv n)
        rcases hstep with hEq | hOp
        · rw [hEq]
          exact ih
        · exact Finset.mem_insert_of_mem hOp
    have hstrict : StrictMono seq := strictMono_nat_of_lt_succ (by
      intro n
      have hne : seq (n + 1) ≠ seq n := by
        intro heq
        have hm := hmv n
        rw [heq] at hm
        exact hnotlonely n ((isMove_self_iff hpos).mp hm)
      exact lt_of_isMove_of_ne hpos (hmv n) hne)
    -- [PROVISIONAL: counting tool] infinitely many strict states cannot lie in the finite opening set.
    have hinf : ((↑(insert (1 / 8 : ℝ) (openingsUpTo ds (9 / 8))) : Set ℝ)).Infinite :=
      Set.infinite_of_injective_forall_mem hstrict.injective
        (fun n => Finset.mem_coe.mpr (hmem n))
    exact hinf (Finset.finite_toSet _)
  let n := Nat.find hhit
  have hhitn : 9 / 8 ≤ seq n := Nat.find_spec hhit
  have hn0 : n ≠ 0 := by
    intro hn
    have hnfind : Nat.find hhit = 0 := by simpa [n] using hn
    have hbad : (9 / 8 : ℝ) ≤ 1 / 8 := by
      simpa [n, seq, hnfind, cascadeSeq_zero] using hhitn
    exact (by norm_num : ¬(9 / 8 : ℝ) ≤ 1 / 8) hbad
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hprev : ¬9 / 8 ≤ seq m := by
    have hmn : m < Nat.find hhit := by omega
    exact Nat.find_min hhit hmn
  have hbelow : seq m < 9 / 8 := lt_of_not_ge hprev
  exact ⟨m, by simpa [seq, hm] using hbelow, by simpa [seq, hm] using hhitn⟩

#print axioms first_crossing_of_no_lonely

private theorem moving_step_gap_lt_quarter {ds : Finset ℝ}
    (hmin : ∀ d ∈ ds, 1 ≤ d) {T : ℝ}
    (hm : IsMove ds T (step ds T)) (hne : step ds T ≠ T) :
    step ds T < T + 1 / 4 := by
  rcases hm with hfix | ⟨d, hd, hw, hstep, hmax⟩
  · exact (hne hfix.2).elim
  · have hdpos : 0 < d := by linarith [hmin d hd]
    obtain ⟨N, hphase, hUV, hgap⟩ := own_opening_phase hdpos hw hstep
    have hdiff : 0 ≤ step ds T - T := by linarith [hUV]
    have hlt : d * (step ds T - T) < 1 / 4 := hgap
    have hfactor : step ds T - T ≤ d * (step ds T - T) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hmin d hd) hdiff
    linarith

#print axioms moving_step_gap_lt_quarter

/-- Whole-family first crossing plus three actual cascade moves bounded by the
paid shifted-anchor handovers. For every normalized pin/order/noBand tuple,
Q is the last actual cascade state below 9/8; its next state crosses 9/8.
The conclusion is only an applicability bridge. It does not assert a lonely
point, a universal time/move bound, or tail completion. -/
theorem whole_family_first_anchor_crossing (g : Fin 7 → ℝ)
    (pin : g 0 = 1) (ordered : Monotone g)
    (noBand : ¬SavedBandClearPoint g) :
    ∃ n : ℕ,
      let ds := Finset.univ.image g
      let Q := cascadeSeq ds (1 / 8) n
      Q < 9 / 8 ∧ 9 / 8 ≤ cascadeSeq ds (1 / 8) (n + 1) ∧
      7 / 8 < Q ∧
      IsMove ds Q (cascadeSeq ds (1 / 8) (n + 1)) ∧
      cascadeSeq ds (1 / 8) (n + 1) < 11 / 8 ∧
      cascadeSeq ds (1 / 8) (n + 2) < 13 / 8 ∧
      cascadeSeq ds (1 / 8) (n + 3) < 15 / 8 ∧
      IsMove ds (cascadeSeq ds (1 / 8) (n + 1)) (cascadeSeq ds (1 / 8) (n + 2)) ∧
      IsMove ds (cascadeSeq ds (1 / 8) (n + 2)) (cascadeSeq ds (1 / 8) (n + 3)) := by
  let ds := Finset.univ.image g
  have hmin : ∀ d ∈ ds, 1 ≤ d := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
    simpa only [pin] using ordered (Fin.zero_le i)
  have hpos : ∀ d ∈ ds, 0 < d := by
    intro d hd
    linarith [hmin d hd]
  have hno := no_lonely_before_anchor g pin noBand
  obtain ⟨n, hQ, hcross⟩ := first_crossing_of_no_lonely hpos hno
  let Q := cascadeSeq ds (1 / 8) n
  have hmove0 : IsMove ds Q (step ds Q) := by
    simpa [Q, cascadeSeq_succ] using cascadeSeq_isMove ds (1 / 8) n
  have hnext : cascadeSeq ds (1 / 8) (n + 1) = step ds Q := by
    simpa [Q] using cascadeSeq_succ ds (1 / 8) n
  have hnotQ : ¬LonelyAt ds Q := hno Q (by
    have hstart := start_le_seq hpos (cascadeSeq_isMove ds (1 / 8)) n
    simpa [Q, cascadeSeq_zero] using hstart) hQ
  have hstrict0 : Q < step ds Q := by
    apply lt_of_isMove_of_ne hpos hmove0
    intro heq
    exact hnotQ ((isMove_self_iff hpos).mp (by simpa [heq] using hmove0))
  have hQgt : 7 / 8 < Q := by
    by_contra hn
    have hQle : Q ≤ 7 / 8 := le_of_not_gt hn
    have hgap := moving_step_gap_lt_quarter hmin hmove0 (ne_of_gt hstrict0)
    have hstepCross : 9 / 8 ≤ step ds Q := by simpa only [hnext] using hcross
    linarith
  have hno2 := saved_noBand_supplies_second_clear_exclusion g noBand
  obtain ⟨v1,hv1,v2,hv2,v3,hv3,
      hne1,hne2,hne3,hne12,hne32,hw1,hw2,hw3,hm1,hm2,hm3,
      hlo1,hhi1,h12,hhi2,h23,hhi3,hcl1,hcl2,hcl3,hbranch,hcases⟩ :=
    second_window_forced_three_handovers hno2 hmin
  -- Y restarts only the same normalized step map at absolute time 9/8; it
  -- changes no physical arrangement, subject, clock, or runner phase.
  let Y : ℕ → ℝ := cascadeSeq ds (9 / 8)
  let X : ℕ → ℝ := fun j => cascadeSeq ds Q (j + 1)
  have hYsucc (j : ℕ) : Y (j + 1) = step ds (Y j) := by
    change cascadeSeq ds (9 / 8) (j + 1) = step ds (cascadeSeq ds (9 / 8) j)
    exact cascadeSeq_succ ds (9 / 8) j
  have hXsucc (j : ℕ) : X (j + 1) = step ds (X j) := by
    change cascadeSeq ds Q ((j + 1) + 1) = step ds (cascadeSeq ds Q (j + 1))
    exact cascadeSeq_succ ds Q (j + 1)
  have hX0 : X 0 = step ds Q := by
    change cascadeSeq ds Q (0 + 1) = step ds (cascadeSeq ds Q 0)
    simpa [cascadeSeq_zero] using cascadeSeq_succ ds Q 0
  have hY0 : Y 0 = 9 / 8 := by simp [Y, cascadeSeq_zero]
  have hY1move : IsMove ds (Y 0) (Y 1) := by
    simpa [Y, cascadeSeq_zero] using cascadeSeq_isMove ds (9 / 8) 0
  have hY1step : Y 1 = step ds (9 / 8) := by
    simpa [Y, cascadeSeq_zero] using cascadeSeq_succ ds (9 / 8) 0
  let V1 := nextOpening v1 ((9 : ℝ) / 8)
  let V2 := nextOpening v2 V1
  let V3 := nextOpening v3 V2
  have hY1 : Y 1 = V1 := isMove_unique hY1move (by simpa [hY0, V1] using hm1)
  have hY2move : IsMove ds (Y 1) (Y 2) := by
    simpa [Y] using cascadeSeq_isMove ds (9 / 8) 1
  have hY2 : Y 2 = V2 :=
    isMove_unique hY2move (by simpa [hY1, V1, V2] using hm2)
  have hY3move : IsMove ds (Y 2) (Y 3) := by
    simpa [Y] using cascadeSeq_isMove ds (9 / 8) 2
  have hY3 : Y 3 = V3 :=
    isMove_unique hY3move (by simpa [hY2, V2, V3] using hm3)
  have hY1hi : Y 1 < 11 / 8 := by simpa [hY1, V1] using hhi1
  have hY2hi : Y 2 < 13 / 8 := by simpa [hY2, V2] using hhi2
  have hY3hi : Y 3 < 15 / 8 := by simpa [hY3, V3] using hhi3
  have hinter : ∀ j : ℕ, Y j ≤ X j ∧ X j ≤ Y (j + 1) := by
    intro j
    induction j with
    | zero =>
      constructor
      · calc
          Y 0 = 9 / 8 := hY0
          _ ≤ cascadeSeq ds (1 / 8) (n + 1) := hcross
          _ = step ds Q := hnext
          _ = X 0 := hX0.symm
      · calc
          X 0 = step ds Q := hX0
          _ ≤ step ds (9 / 8) := step_monotone hpos (by linarith [hQ])
          _ = Y 1 := hY1step.symm
    | succ j ih =>
      constructor
      · calc
          Y (j + 1) = step ds (Y j) := hYsucc j
          _ ≤ step ds (X j) := step_monotone hpos ih.1
          _ = X (j + 1) := (hXsucc j).symm
      · calc
          X (j + 1) = step ds (X j) := hXsucc j
          _ ≤ step ds (Y (j + 1)) := step_monotone hpos ih.2
          _ = Y (j + 1 + 1) := (hYsucc (j + 1)).symm
  have hT1 : cascadeSeq ds (1 / 8) (n + 1) = X 0 := by
    calc
      cascadeSeq ds (1 / 8) (n + 1) = step ds Q := hnext
      _ = X 0 := hX0.symm
  have hT2 : cascadeSeq ds (1 / 8) (n + 2) = X 1 := by
    calc
      cascadeSeq ds (1 / 8) (n + 2) = step ds (cascadeSeq ds (1 / 8) (n + 1)) :=
        cascadeSeq_succ ds (1 / 8) (n + 1)
      _ = step ds (X 0) := by rw [hT1]
      _ = X 1 := (hXsucc 0).symm
  have hT3 : cascadeSeq ds (1 / 8) (n + 3) = X 2 := by
    calc
      cascadeSeq ds (1 / 8) (n + 3) = step ds (cascadeSeq ds (1 / 8) (n + 2)) :=
        cascadeSeq_succ ds (1 / 8) (n + 2)
      _ = step ds (X 1) := by rw [hT2]
      _ = X 2 := (hXsucc 1).symm
  refine ⟨n, ?_⟩
  dsimp [Q, ds]
  refine ⟨hQ, hcross, hQgt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hT1] using cascadeSeq_isMove ds (1 / 8) n
  · calc
      cascadeSeq ds (1 / 8) (n + 1) = X 0 := hT1
      _ ≤ Y 1 := hinter 0 |>.2
      _ < 11 / 8 := hY1hi
  · calc
      cascadeSeq ds (1 / 8) (n + 2) = X 1 := hT2
      _ ≤ Y 2 := hinter 1 |>.2
      _ < 13 / 8 := hY2hi
  · calc
      cascadeSeq ds (1 / 8) (n + 3) = X 2 := hT3
      _ ≤ Y 3 := hinter 2 |>.2
      _ < 15 / 8 := hY3hi
  · simpa [hT1, hT2] using cascadeSeq_isMove ds (1 / 8) (n + 1)
  · simpa [hT2, hT3] using cascadeSeq_isMove ds (1 / 8) (n + 2)

#print axioms whole_family_first_anchor_crossing

end N8Review.ComparableTailAnchorCrossingV4
