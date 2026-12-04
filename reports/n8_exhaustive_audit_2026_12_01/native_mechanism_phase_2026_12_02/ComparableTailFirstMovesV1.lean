import Fresh.Cascade

/-! Application to the actual normalized no-clear residual: two forced native
handoffs. Short endpoint estimates exclude the fixed branches only; this is
not a global move budget or a claim of isolation. -/
namespace N8Review.ComparableTailFirstMoves
open Fresh Fresh.Cascade

noncomputable def NoFirstClear (ds : Finset ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → R ≤ 7 → ¬ LonelyAt ds (R/8)

/-- Exact source shape of BandNoCarve.BandClearPoint, kept report-local to
avoid importing its unchecked historical assembly closure. -/
noncomputable def SavedBandClearPoint (g : Fin 7 → ℝ) : Prop :=
  ∃ R : ℝ, 1 ≤ R ∧ R ≤ 15 ∧ (R ≤ 7 ∨ 9 ≤ R) ∧
    ∀ i, (1/8 : ℝ) ≤ distInt (g i * (R/8))

theorem saved_noBand_supplies_first_clear_exclusion (g : Fin 7 → ℝ)
    (h : ¬ SavedBandClearPoint g) :
    NoFirstClear (Finset.univ.image g) := by
  intro R hlo hhi hc
  apply h
  refine ⟨R,hlo,by linarith,Or.inl hhi,?_⟩
  intro i
  exact hc (g i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

private theorem choose_actual {ds : Finset ℝ} {T : ℝ}
    (hn : ¬ LonelyAt ds T) :
    ∃ b ∈ ds, InWay b T ∧ IsMove ds T (nextOpening b T) := by
  rcases isMove_step ds T with h | ⟨b,hb,hw,he,hmax⟩
  · exact (hn (fun d hd => not_inWay_iff.mp (h.1 d hd))).elim
  · refine ⟨b,hb,hw,Or.inr ⟨b,hb,hw,rfl,?_⟩⟩
    simpa only [he] using hmax

private theorem first_opening_bound {b : ℝ} (hb : 1 ≤ b)
    (hw : InWay b (1/8)) : nextOpening b (1/8) < 9/56 := by
  have hp : 0 < b := by linarith
  obtain ⟨J,hJ⟩ := exists_near_int hw
  have hj := abs_lt.mp hJ
  have hJpos : (0 : ℝ) < (J : ℝ) := by nlinarith [hj.2]
  have hJi : (1 : ℤ) ≤ J := by exact_mod_cast hJpos
  have hJr : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJi
  rw [nextOpening_eq hJ, div_lt_iff₀ hp]
  nlinarith [hj.1]

private theorem opening_increment_bound {c T : ℝ} (hc : 1 ≤ c)
    (hw : InWay c T) : nextOpening c T < T+1/4 := by
  have hp : 0 < c := by linarith
  obtain ⟨J,hJ⟩ := exists_near_int hw
  have hj := abs_lt.mp hJ
  rw [nextOpening_eq hJ, div_lt_iff₀ hp]
  nlinarith [hj.1]

theorem forced_two_actual_handovers {ds : Finset ℝ}
    (hmin : ∀ d ∈ ds, 1 ≤ d) (hn : NoFirstClear ds) :
    ∃ b ∈ ds, ∃ c ∈ ds,
      let B := nextOpening b (1/8)
      let C := nextOpening c B
      b ≠ c ∧ InWay b (1/8) ∧ InWay c B ∧
      IsMove ds (1/8) B ∧ IsMove ds B C ∧
      1/8 < B ∧ B < 9/56 ∧ B < C ∧ C < 23/56 ∧
      ¬ InWay b B ∧ ¬ InWay c C ∧ ∃ e ∈ ds, e ≠ c ∧ InWay e C := by
  have hpos : ∀ d ∈ ds, 0 < d := by intro d hd; linarith [hmin d hd]
  have hnT : ¬ LonelyAt ds (1/8) := hn 1 le_rfl (by norm_num)
  obtain ⟨b,hb,hw,hm⟩ := choose_actual hnT
  let B := nextOpening b (1/8)
  have hTB : (1:ℝ)/8 < B := lt_nextOpening (hpos b hb) hw
  have hB : B < 9/56 := first_opening_bound (hmin b hb) hw
  have hnb : ¬ InWay b B := not_inWay_at_nextOpening (hpos b hb)
  have hnB : ¬ LonelyAt ds B := by
    have h := hn (8*B) (by linarith) (by linarith)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0)] using h
  obtain ⟨c,hc,hwc,hmc⟩ := choose_actual hnB
  let C := nextOpening c B
  have hBC : B < C := lt_nextOpening (hpos c hc) hwc
  have hC : C < 23/56 := by
    have := opening_increment_bound (hmin c hc) hwc
    change C < B+1/4 at this
    linarith
  have hnc : ¬ InWay c C := not_inWay_at_nextOpening (hpos c hc)
  have hnC : ¬ LonelyAt ds C := by
    have h := hn (8*C) (by linarith) (by linarith)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0)] using h
  have he : ∃ e ∈ ds, InWay e C := by
    by_contra h
    push_neg at h
    exact hnC (fun e he => not_inWay_iff.mp (h e he))
  obtain ⟨e,he,hwe⟩ := he
  refine ⟨b,hb,c,hc,?_,hw,hwc,hm,hmc,hTB,hB,hBC,hC,hnb,hnc,e,he,?_,hwe⟩
  · intro h; subst c; exact hnb hwc
  · intro h; subst e; exact hnc hwe

#print axioms saved_noBand_supplies_first_clear_exclusion
#print axioms forced_two_actual_handovers
end N8Review.ComparableTailFirstMoves
