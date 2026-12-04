import TailFreshSlowReturnContinuationV7

set_option maxHeartbeats 800000

/-! Actual maximum-selector continuation in the fresh-at-C, slow-c-return
branch. It reuses the checked finite-tail recapture result for c's clearance
when b wins, and exact own-opening retention when c wins. -/
namespace N8Review.TailFreshSlowReturnResolutionV11
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves N8Review.TailThirdHandover

private theorem opening_gap_local {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have h := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by rw [nextOpening_eq hN]; field_simp
  exact ⟨sub_pos.mpr (lt_nextOpening hs hw),by rw [mul_sub,hopen]; nlinarith [h.1]⟩

private theorem clear_after_own_exit (s U V : ℝ) (N : ℤ)
    (hs : (0:ℝ) ≤ s) (hopen : s*U=(N:ℝ)+1/8) (hUV : U≤V) (htravel : s*(V-U)<3/4) :
    ¬InWay s V := by
  apply not_inWay_iff.mpr
  apply clear_of_window N
  · rw [←hopen]
    exact mul_le_mul_of_nonneg_left hUV hs
  · have hmul : s*V=s*U+s*(V-U) := by ring
    rw [hopen] at hmul
    nlinarith [hmul,htravel]

private theorem choose_outsider {ds : Finset ℝ} (hno : NoFirstClear ds)
    (b c f P : ℝ) (hbclear : ¬InWay b P) (hcclear : ¬InWay c P)
    (hfclear : ¬InWay f P) (h1clear : ¬InWay 1 P)
    (hlo : 1/8<P) (hhi : P<7/8) :
    ∃ x∈ds, x≠b ∧ x≠c ∧ x≠f ∧ x≠1 ∧ InWay x P ∧
      IsMove ds P (nextOpening x P) := by
  have hn : ¬LonelyAt ds P := by
    have hh := hno (8*P) (by linarith) (by linarith)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ)≠0)] using hh
  obtain ⟨j,hj,hwj⟩ : ∃ j∈ds, InWay j P := by
    by_contra hnone
    push Not at hnone
    exact hn (fun j hj => not_inWay_iff.mp (hnone j hj))
  obtain ⟨x,hx,hwx,hm⟩ : ∃ x∈ds, InWay x P ∧ IsMove ds P (nextOpening x P) := by
    rcases isMove_step ds P with hfix | ⟨x,hx,hwx,heq,hmax⟩
    · exact (hfix.1 j hj hwj).elim
    · exact ⟨x,hx,hwx,Or.inr ⟨x,hx,hwx,rfl,by simpa only [heq] using hmax⟩⟩
  refine ⟨x,hx,?_,?_,?_,?_,hwx,hm⟩
  · intro h; subst x; exact hbclear hwx
  · intro h; subst x; exact hcclear hwx
  · intro h; subst x; exact hfclear hwx
  · intro h; subst x; exact h1clear hwx

/-- Actual selector b: the accepted returned-second law makes c clear at b's
selected opening, while the incoming slow-f face keeps f clear. No core premise
is supplied. -/
theorem b_selected_at_E_forces_outsider {ds : Finset ℝ} (hno : NoFirstClear ds)
    {b c f E F : ℝ} (hbmem : b∈ds) (hcmem : c∈ds)
    (hb : 0<b) (hc : 0<c) (hf : 0<f)
    (hwbE : InWay b E) (hwcE : InWay c E)
    (hmEF : IsMove ds E F) (hF : F=nextOpening b E)
    (N : ℤ) (hopenF : f*E=(N:ℝ)+1/8)
    (hslow : 8*f<3*c) (hcb : 3*c<b) (hb19 : 19<b)
    (hElo : 1/8<E) (hEhi : E<1/3) :
    ∃ x∈ds, x≠b ∧ x≠c ∧ x≠f ∧ x≠1 ∧ InWay x F ∧
      IsMove ds F (nextOpening x F) := by
  have hgap := opening_gap_local hb hwbE
  have hEF : E<F := by rw [hF]; exact lt_nextOpening hb hwbE
  have hFlo : 1/8<F := hElo.trans hEF
  have hbgap : b*(F-E)<1/4 := by rw [hF]; exact hgap.2
  have hFhi : F<79/228 := by
    have hbsmall : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
    have hgap' : F-E<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by nlinarith [hbgap])
    linarith
  have hmB : IsMove ds E (nextOpening b E) := by simpa [hF] using hmEF
  have hFclearc : ¬InWay c F := by
    intro hcF
    have hcF' : InWay c (nextOpening b E) := by simpa [hF] using hcF
    have h := returned_second_excludes_first hb hc hcmem hwbE hwcE hmB hcF'
    linarith [h.1,hcb,hc]
  have hratio : f/b<1/8 := by
    have hfb : 8*f<b := by linarith [hslow,hcb]
    exact (div_lt_iff₀ hb).2 (by nlinarith [hfb])
  have htravel : f*(F-E)<3/4 := by
    have hmul : (f/b)*(b*(F-E))=f*(F-E) := by field_simp [hb.ne'] <;> ring
    have hprod := mul_lt_mul_of_pos_left hbgap (show 0<f/b by positivity)
    rw [hmul] at hprod
    have hsmall : (f/b)*(1/4)<1/32 := by nlinarith [hratio]
    nlinarith [hprod,hsmall]
  have hclearf : ¬InWay f F := clear_after_own_exit f E F N hf.le hopenF hEF.le htravel
  have hclearb : ¬InWay b F := by rw [hF]; exact not_inWay_at_nextOpening hb
  have hFupper : F<7/8 := by linarith [hFhi]
  exact choose_outsider hno b c f F hclearb hFclearc hclearf
    (by
      apply not_inWay_iff.mpr
      have hh : (1/8:ℝ)≤distInt F := by
        apply clear_of_window (0:ℤ)
        · norm_num; exact hFlo.le
        · norm_num; linarith [hFupper]
      simpa only [one_mul] using hh)
    hFlo hFupper

/-- Actual selector c: f remains clear at c's opening. If b is clear there,
noBand forces an outsider; if b remains active, the actual next selector is b
or an outsider. A b selection then clears the entire triple at its opening. -/
theorem c_selected_intervene_or_resolve {ds : Finset ℝ} (hno : NoFirstClear ds)
    {b c f E F : ℝ} (hbmem : b∈ds) (hcmem : c∈ds)
    (hb : 0<b) (hc : 0<c) (hf : 0<f)
    (hwcE : InWay c E) (hmEF : IsMove ds E F) (hF : F=nextOpening c E)
    (N : ℤ) (hopenF : f*E=(N:ℝ)+1/8)
    (hslow : 8*f<3*c) (hcb : 3*c<b) (hc19 : 19/3<c) (hb19 : 19<b)
    (hElo : 1/8<E) (hEhi : E<1/3) :
    (∃ x∈ds, x≠b ∧ x≠c ∧ x≠f ∧ x≠1 ∧ InWay x F ∧
       IsMove ds F (nextOpening x F)) ∨
    (InWay b F ∧ ∃ q∈ds, q≠c ∧ q≠f ∧ q≠1 ∧ InWay q F ∧
       IsMove ds F (nextOpening q F) ∧
       (q≠b ∨ ∃ x∈ds, x≠b ∧ x≠c ∧ x≠f ∧ x≠1 ∧
         InWay x (nextOpening b F) ∧ IsMove ds (nextOpening b F) (nextOpening x (nextOpening b F)))) := by
  have hgap := opening_gap_local hc hwcE
  have hEF : E<F := by rw [hF]; exact lt_nextOpening hc hwcE
  have hFlo : 1/8<F := hElo.trans hEF
  have hcgapInitial : c*(F-E)<1/4 := by rw [hF]; exact hgap.2
  have hFhi : F<85/228 := by
    have hcsmall : (1/4:ℝ)/c<3/76 := (div_lt_iff₀ hc).2 (by nlinarith [hc19])
    have hgap' : F-E<(1/4:ℝ)/c := (lt_div_iff₀ hc).2 (by nlinarith [hcgapInitial])
    linarith
  have hratio : f/c<3/8 := by
    exact (div_lt_iff₀ hc).2 (by nlinarith [hslow])
  have htravel : f*(F-E)<3/4 := by
    have hmul : (f/c)*(c*(F-E))=f*(F-E) := by field_simp [hc.ne'] <;> ring
    have hprod := mul_lt_mul_of_pos_left hcgapInitial (show 0<f/c by positivity)
    rw [hmul] at hprod
    have hsmall : (f/c)*(1/4)<3/32 := by nlinarith [hratio]
    nlinarith [hprod,hsmall]
  have hclearf : ¬InWay f F := clear_after_own_exit f E F N hf.le hopenF hEF.le htravel
  have hclearc : ¬InWay c F := by rw [hF]; exact not_inWay_at_nextOpening hc
  have hFupper : F<85/228 := hFhi
  have hFbelow : F<7/8 := by linarith
  have h1clear : ¬InWay 1 F := by
    apply not_inWay_iff.mpr
    have hh : (1/8:ℝ)≤distInt F := by
      apply clear_of_window (0:ℤ)
      · norm_num; exact hFlo.le
      · norm_num; linarith [hFbelow]
    simpa only [one_mul] using hh
  by_cases hbF : InWay b F
  · obtain ⟨q,hq,hwq,hmF⟩ : ∃ q∈ds, InWay q F ∧ IsMove ds F (nextOpening q F) := by
      rcases isMove_step ds F with hfix | ⟨q,hq,hwq,heq,hmax⟩
      · exact (hfix.1 b hbmem hbF).elim
      · exact ⟨q,hq,hwq,Or.inr ⟨q,hq,hwq,rfl,by simpa only [heq] using hmax⟩⟩
    have hqnotc : q≠c := by intro h; subst q; exact hclearc hwq
    have hqnotf : q≠f := by intro h; subst q; exact hclearf hwq
    have hqnot1 : q≠1 := by intro h; subst q; exact h1clear hwq
    by_cases hqb : q=b
    · subst q
      let G := nextOpening b F
      have hgapB := opening_gap_local hb hbF
      have hFG : F<G := by dsimp [G]; exact lt_nextOpening hb hbF
      obtain ⟨M,hM⟩ := exists_near_int hbF
      have hopenB : b*G=(M:ℝ)+1/8 := by dsimp [G]; rw [nextOpening_eq hM]; field_simp
      obtain ⟨L,hL⟩ := exists_near_int hwcE
      have hopenC : c*F=(L:ℝ)+1/8 := by rw [hF,nextOpening_eq hL]; field_simp
      have hcgapG : c*(G-F)<1/12 := by
        have hmul := hgapB.2
        have hcbound : c/b<1/3 := by exact (div_lt_iff₀ hb).2 (by nlinarith [hcb])
        have hprod := mul_lt_mul_of_pos_left hmul (show 0<c/b by positivity)
        rw [show (c/b)*(b*(G-F))=c*(G-F) by field_simp [hb.ne'] <;> ring] at hprod
        nlinarith [hcbound]
      have hclearcG : ¬InWay c G := by
        apply not_inWay_iff.mpr
        have hCG : c*G=c*F+c*(G-F) := by ring
        rw [hopenC] at hCG
        apply clear_of_window L
        · nlinarith [hCG,mul_nonneg hc.le (sub_nonneg.mpr hFG.le)]
        · nlinarith [hCG,hcgapG]
      have hratioFB : f/b<1/8 := by exact (div_lt_iff₀ hb).2 (by nlinarith [hslow,hcb])
      have htravelFG : f*(G-E)<1/8 := by
        have hFE := htravel
        have hFG := hgapB.2
        have hmul1 : f*(F-E)=(f/c)*(c*(F-E)) := by field_simp [hc.ne'] <;> ring
        have hmul2 : f*(G-F)=(f/b)*(b*(G-F)) := by field_simp [hb.ne'] <;> ring
        have hprod1 := mul_lt_mul_of_pos_left hcgapInitial (show 0<f/c by positivity)
        rw [← hmul1] at hprod1
        have hsmall1 : f*(F-E)<3/32 := by nlinarith [hprod1,hratio]
        have hsmall2 : f*(G-F)<1/32 := by nlinarith [hFG,hratioFB,hmul2]
        rw [show G-E=(F-E)+(G-F) by ring]
        nlinarith
      have hEF : E<F := by rw [hF]; exact lt_nextOpening hc hwcE
      have hclearfG : ¬InWay f G := clear_after_own_exit f E G N hf.le hopenF (le_of_lt (hEF.trans hFG)) (by linarith [htravelFG])
      have hGhi : G<22/57 := by
        have hbsmall : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
        have hbgap : b*(G-F)<1/4 := by dsimp [G]; exact hgapB.2
        have hGgap : G-F<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by nlinarith [hbgap])
        linarith [hFhi,hGgap,hbsmall]
      have hGlow : 1/8<G := by linarith [hFlo,hgapB.1]
      have hclearbG : ¬InWay b G := by rw [show G=nextOpening b F by rfl]; exact not_inWay_at_nextOpening hb
      have h1clearG : ¬InWay 1 G := by
        apply not_inWay_iff.mpr
        have hh : (1/8:ℝ)≤distInt G := by
          apply clear_of_window (0:ℤ)
          · norm_num; exact hGlow.le
          · norm_num; linarith [hGhi]
        simpa only [one_mul] using hh
      have hout := choose_outsider hno b c f G hclearbG hclearcG hclearfG h1clearG hGlow (by linarith [hGhi])
      exact Or.inr ⟨hbF, b, hbmem,
        (by intro heq; subst c; nlinarith [hc,hcb]),
        (by intro heq; rw [heq] at hslow; nlinarith [hcb]),
        (by intro heq; subst b; linarith [hb19]), hbF, hmF, Or.inr hout⟩
    · refine Or.inr ⟨hbF,q,hq,hqnotc,hqnotf,hqnot1,hwq,hmF,Or.inl hqb⟩
  · exact Or.inl (choose_outsider hno b c f F hbF hclearc hclearf h1clear hFlo hFbelow)

#print axioms opening_gap_local
#print axioms clear_after_own_exit
#print axioms choose_outsider
#print axioms b_selected_at_E_forces_outsider
#print axioms c_selected_intervene_or_resolve
end N8Review.TailFreshSlowReturnResolutionV11
