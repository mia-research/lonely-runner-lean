import TailThirdHandoverV2

/-! Actual continuation of the narrow repeated-first-setter branch.
The pair resolution reuses the paid own-opening retention argument at the
actual maximum-selected endpoint. It does not assume a supplied clear core.
An outsider selected instead is kept as a separate genuine branch. -/
namespace N8Review.TailPairReturnResolution
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves N8Review.ComparableTailApplication
open N8Review.TailThirdHandover

private theorem repeated_pair_clear {T b c : ℝ} (hb : 0<b) (hc : 0<c)
    (hwc : InWay c (nextOpening b T))
    (hwb : InWay b (nextOpening c (nextOpening b T))) (hs : 3*c<b) :
    let C := nextOpening c (nextOpening b T)
    let D := nextOpening b C
    ¬ InWay b D ∧ ¬ InWay c D ∧ C<D ∧ b*(D-C)<1/4 := by
  let B := nextOpening b T
  let C := nextOpening c B
  let D := nextOpening b C
  obtain ⟨L,hL⟩ := exists_near_int hwc
  obtain ⟨M,hM⟩ := exists_near_int hwb
  have hcC : c*C=(L : ℝ)+1/8 := by
    dsimp [C]; rw [nextOpening_eq hL]; field_simp
  have hbD : b*D=(M : ℝ)+1/8 := by
    dsimp [D]; rw [nextOpening_eq hM]; field_simp
  have hCD : C<D := lt_nextOpening hb hwb
  have hm := abs_lt.mp hM
  have htravel : b*(D-C)<1/4 := by nlinarith [hm.1]
  have hsmall : c*(D-C)<1/12 := by
    have hp := mul_lt_mul_of_pos_right hs (sub_pos.mpr hCD)
    nlinarith
  have hlo : (L : ℝ)+1/8≤c*D := by
    have hp := mul_pos hc (sub_pos.mpr hCD)
    nlinarith
  have hhi : c*D<(L : ℝ)+5/24 := by nlinarith
  exact ⟨not_inWay_at_nextOpening hb,
    not_inWay_iff.mpr (clear_of_window L hlo (by linarith)),hCD,htravel⟩

/-- The first repeated setter either gives way to a genuinely different
third setter, or its actual return resolves the pair and forces a different
fourth setter. All displayed moves are full-set native maxima. -/
theorem normalized_tail_forces_outsider (g : Fin 7 → ℝ)
    (pin : g 0=1) (ordered : Monotone g) (noBand : ¬ SavedBandClearPoint g) :
    ∃ b∈Finset.univ.image g, ∃ c∈Finset.univ.image g,
      let ds := Finset.univ.image g
      let B := nextOpening b (1/8)
      let C := nextOpening c B
      b≠c ∧ InWay b (1/8) ∧ InWay c B ∧
      IsMove ds (1/8) B ∧ IsMove ds B C ∧
      ((∃ e∈ds, e≠b ∧ e≠c ∧ InWay e C ∧ IsMove ds C (nextOpening e C)) ∨
       (let D := nextOpening b C;
        InWay b C ∧ 3*c<b ∧ IsMove ds C D ∧
        ¬ InWay b D ∧ ¬ InWay c D ∧ ¬ InWay 1 D ∧
        C<D ∧ D<37/56 ∧
        ∃ f∈ds, f≠b ∧ f≠c ∧ f≠1 ∧ InWay f D ∧ IsMove ds D (nextOpening f D))) := by
  classical
  let ds := Finset.univ.image g
  have hmin : ∀ s : ℝ, s ∈ ds → (1 : ℝ) ≤ s := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    have hh := ordered (Fin.zero_le i)
    simpa only [pin] using hh
  have hpos : ∀ s∈ds, 0<s := by intro s hs; linarith [hmin s hs]
  obtain ⟨b,hb,c,hc,e,he,hbc,hwb,hwc,hwe,hm1,hm2,hm3,hec,hreturned,hcases⟩ :=
    normalized_tail_third_handover g pin ordered noBand
  let B := nextOpening b (1/8)
  let C := nextOpening c B
  refine ⟨b,hb,c,hc,hbc,hwb,hwc,hm1,hm2,?_⟩
  rcases hcases with hnew | ⟨heb,hs,hfresh,hphase⟩
  · exact Or.inl ⟨e,he,hnew.1,hnew.2,hwe,hm3⟩
  · right
    subst e
    let D := nextOpening b C
    obtain ⟨hnbD,hncD,hCD,htravel⟩ := repeated_pair_clear (hpos b hb) (hpos c hc) hwc hwe hs
    have hTB : (1:ℝ)/8<B := lt_nextOpening (hpos b hb) hwb
    have hBC : B<C := lt_nextOpening (hpos c hc) hwc
    -- The already checked endpoint bound applies to these same actual
    -- states by native move uniqueness, even when setter openings tie.
    obtain ⟨b0,hb0,c0,hc0,hbc0,hwb0,hwc0,hm10,hm20,hTB0,hB0,hBC0,hC0,rest⟩ :=
      normalized_tail_forced_two_handovers g pin ordered noBand
    have hBeq : B=nextOpening b0 (1/8) := isMove_unique hm1 hm10
    have hCeq : C=nextOpening c0 (nextOpening b0 (1/8)) := by
      apply isMove_unique (ds := ds) (t := nextOpening b0 (1/8))
      · simpa only [←hBeq] using hm2
      · exact hm20
    have hCbound : C<23/56 := by rw [hCeq]; exact hC0
    have hDinc : D-C<1/4 := by
      have hp := mul_le_mul_of_nonneg_right (hmin b hb) (sub_nonneg.mpr hCD.le)
      change b*(D-C)<1/4 at htravel
      nlinarith
    have hDbound : D<37/56 := by linarith
    have hDlow : (1:ℝ)/8<D := by linarith
    have hn1D : ¬ InWay 1 D := by
      apply not_inWay_iff.mpr
      have hclear : (1/8 : ℝ)≤distInt D := by
        apply clear_of_window (0 : ℤ)
        · norm_num; linarith
        · norm_num; linarith
      simpa only [one_mul] using hclear
    have hnD : ¬ LonelyAt ds D := by
      have hh := saved_noBand_supplies_first_clear_exclusion g noBand (8*D)
        (by linarith) (by linarith)
      simpa only [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ)≠0)] using hh
    obtain ⟨j,hj,hwj⟩ : ∃ j∈ds, InWay j D := by
      by_contra h
      push Not at h
      exact hnD (fun j hj => not_inWay_iff.mp (h j hj))
    obtain ⟨f,hf,hwf,hm4⟩ : ∃ f∈ds, InWay f D ∧ IsMove ds D (nextOpening f D) := by
      rcases isMove_step ds D with h | ⟨f,hf,hwf,heq,hmax⟩
      · exact (h.1 j hj hwj).elim
      · refine ⟨f,hf,hwf,Or.inr ⟨f,hf,hwf,rfl,?_⟩⟩
        simpa only [heq] using hmax
    refine ⟨hwe,hs,hm3,hnbD,hncD,hn1D,hCD,hDbound,f,hf,?_,?_,?_,hwf,hm4⟩
    · intro h; subst f; exact hnbD hwf
    · intro h; subst f; exact hncD hwf
    · intro h; subst f; exact hn1D hwf

#print axioms repeated_pair_clear
#print axioms normalized_tail_forces_outsider
end N8Review.TailPairReturnResolution
