import TailReturningBRollingDec3EntryV5
import TailFreshAtEGapRatioDec3V3
import ZCodeTailKOneActiveDec4CoreV1
import ZCodeTailKOneActiveDec4CasesV1

set_option maxHeartbeats 800000

/-! Raw-prefix join for the two disjoint one-active-at-`K` branches
(`InWay c K ∧ ¬InWay f K` and `¬InWay c K ∧ InWay f K`) in the actual `q = b`,
`K = nextOpening b J` continuation of `TailReturningBRollingDec3EntryV5`.
Uses the exact same `q`, `K`, and `r` witnesses produced by
`actual_prefix_qb_resolves_at_K`; derives each active reader's speed separation
strictly from its own active-at-`K` history; leaves `q ≠ b`, both-active-at-`K`,
and both-clear-at-`K` as explicit separate branches (with both-clear already
handled by `actual_prefix_qb_resolves_at_K` and both-active owned separately). -/
namespace N8Review.ZCodeTailKOneActiveDec4JoinV1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.TailFreshOutsiderRollingDec3EntryV4
open N8Review.TailReturningBRollingDec3EntryV5
open N8Review.ZCodeTailKOneActiveDec4CoreV1
open N8Review.ZCodeTailKOneActiveDec4CasesV1

/-- Raw-prefix composition for the `q = b`, `K = nextOpening b J` one-active
branches. Neither one-active branch borrows hypotheses from the both-active-at-`K`
theorem: `7 * f < 3 * c` and `3 * x < b` come from the earlier raw prefix,
`7 * x < 3 * c` is derived only when `InWay c K`, and `15 * x < 7 * f` (hence
`5 * x < c`) is derived only when `InWay f K`. In the `f`-only-active branch,
every continuation forces an actual genuine outsider outside `{1, b, c, f, x}`. -/
theorem actual_prefix_one_active_K_join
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
            COnlyKOutcome ds b c f x K r) ∧
          (¬InWay c K → InWay f K →
            ¬InWay f H ∧ 15 * x < 7 * f ∧ 5 * x < c ∧
            nextOpening f K ≤ nextOpening r K ∧
            FOnlyKOutcome ds b c f x K r ∧
            ∃ P u : ℝ, K ≤ P ∧ GenuineOutsiderAt ds b c f x P u)) := by
  have hb : 0 < b := by linarith [hmin b hbmem]
  have hc : 0 < c := by linarith [hmin c hcmem]
  have hf : 0 < f := by linarith [hmin f hfmem]
  have hx : 0 < x := by linarith [hmin x hxmem]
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
  have hHhi : H < 91 / 228 := by linarith [hEhi, hEFtime, hFGtime, hGHtime]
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
    have hcontC := c_only_active_K_continues hno hmin hbmem hcmem hfmem hxmem
      hb19 hc19 hcb hratios.1 hlate.1 hsepC.2 hHlo hHhi
      hwfD hE hwbE hF hwcF hG hwBG hH hwxH hJ hwBJ hK
      hbclear hxclear h1clear hcK hfclearK hr hwr hmK
    exact ⟨hsepC.1, hsepC.2, hcontC.1, hcontC.2⟩
  · intro hcclearK hfK
    have hsepF := actual_history_f_active_K_separates_x hb hc hf hx hcb hratios.1
      hwfD hE hwbE hF hwcF hG hwBG hH hwxH hJ hwBJ hK hfK
    have hcontF := f_only_active_K_forces_outsider hno hmin hbmem hcmem hfmem hxmem
      hb19 hc19 hcb hratios.1 hlate.1 hsepF.2.1 hsepF.2.2 hHlo hHhi
      hwxH hJ hwBJ hK hbclear hxclear h1clear hcclearK hfK hr hwr hmK
    exact ⟨hsepF.1, hsepF.2.1, hsepF.2.2, hcontF.1, hcontF.2,
      f_only_K_outcome_yields_outsider hcontF.2⟩

/-- Normalized-image adapter connecting `g : Fin 7 → ℝ` with `g 0 = 1`,
`Monotone g`, and `¬SavedBandClearPoint g` to `actual_prefix_one_active_K_join`.
Physical per-subject isolation still requires the explicit arrangement/`d_min`/
normalized-image/time-rescale bridge and resolution of remaining tail branches. -/
theorem normalized_prefix_one_active_K_join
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
            COnlyKOutcome ds b c f x K r) ∧
          (¬InWay c K → InWay f K →
            ¬InWay f H ∧ 15 * x < 7 * f ∧ 5 * x < c ∧
            nextOpening f K ≤ nextOpening r K ∧
            FOnlyKOutcome ds b c f x K r ∧
            ∃ P u : ℝ, K ≤ P ∧ GenuineOutsiderAt ds b c f x P u)) := by
  have hno := saved_noBand_supplies_first_clear_exclusion g noBand
  have hmin : ∀ u : ℝ, u ∈ Finset.univ.image g → (1 : ℝ) ≤ u := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    simpa only [pin] using ordered (Fin.zero_le i)
  exact actual_prefix_one_active_K_join hno hmin
    hbmem hcmem hfmem hxmem hxb hxc hxf hx1 hb19 hc19 hcb hElo hEhi
    hwbT hB hmTB hwcB hC hwbC hmBC hD hwfD hE hmDE hwbE hF hmEF
    hwcF hfreshC hclearcE hG hmFG hwBG hH hmGH hwxH hJ hmHJ hwBJ

#print axioms actual_prefix_one_active_K_join
#print axioms normalized_prefix_one_active_K_join
end N8Review.ZCodeTailKOneActiveDec4JoinV1
