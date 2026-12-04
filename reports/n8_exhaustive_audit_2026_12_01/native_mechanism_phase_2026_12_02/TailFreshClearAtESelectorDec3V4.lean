import TailFreshAtEGapRatioDec3V3
import TailFreshSlowReturnContinuationV2

set_option maxHeartbeats 800000

/-! Actual selector tree after b is selected at E in the fresh-f@C,
c-clear-at-E branch. It uses the accepted event-to-ratio adapter only when c
actually returns by F. -/
namespace N8Review.TailFreshClearAtESelectorDec3V4
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailFreshSlowReturnContinuation
open N8Review.TailFreshAtEGapRatioDec3V3

noncomputable def OutsiderAt (ds : Finset ℝ) (b c f P : ℝ) : Prop :=
  ∃ x∈ds, x≠b ∧ x≠c ∧ x≠f ∧ x≠1 ∧ InWay x P ∧
    IsMove ds P (nextOpening x P)

private theorem opening_gap {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by
    rw [nextOpening_eq hN]
    field_simp
  exact ⟨sub_pos.mpr (lt_nextOpening hs hw),by
    rw [mul_sub,hopen]
    nlinarith [habs.1]⟩

private theorem active_after_own_exit {s C V : ℝ} {N : ℤ}
    (hs : 0<s) (hphase : s*C=(N:ℝ)+1/8) (hCV : C<V)
    (hway : InWay s V) : 3/4<s*(V-C) := by
  obtain ⟨M,hM⟩ := exists_near_int hway
  have habs := abs_lt.mp hM
  have hMgtR : (N:ℝ)<(M:ℝ) := by
    have hCV' := mul_lt_mul_of_pos_left hCV hs
    nlinarith [habs.2]
  have hMgt : N<M := by exact_mod_cast hMgtR
  have hMle : N+1≤M := by omega
  have hMleR : (N:ℝ)+1≤(M:ℝ) := by exact_mod_cast hMle
  rw [mul_sub,hphase]
  nlinarith [habs.1,hMleR]

private theorem clear_from_opening {s P Q : ℝ} {N : ℤ}
    (hphase : s*P=(N:ℝ)+1/8) (hs : (0:ℝ) ≤ s) (hPQ : P ≤ Q)
    (htravel : s*(Q-P)<3/4) : ¬InWay s Q := by
  apply not_inWay_iff.mpr
  apply clear_of_window N
  · rw [←hphase]
    exact mul_le_mul_of_nonneg_left hPQ hs
  · have hmul : s*Q=s*P+s*(Q-P) := by ring
    rw [hphase] at hmul
    nlinarith [hmul,htravel]

private theorem anchor_clear {P : ℝ} (hlo : 1/8<P) (hhi : P<7/8) :
    ¬InWay 1 P := by
  apply not_inWay_iff.mpr
  have hh : (1/8:ℝ)≤distInt P := by
    apply clear_of_window (0:ℤ)
    · norm_num; linarith
    · norm_num; linarith
  simpa only [one_mul] using hh

private theorem actual_step_at_no_first_clear {ds : Finset ℝ}
    (hno : NoFirstClear ds) {P : ℝ} (hlo : 1/8<P) (hhi : P<7/8) :
    ∃ x∈ds, InWay x P ∧ IsMove ds P (nextOpening x P) := by
  have hnot : ¬LonelyAt ds P := by
    have hh := hno (8*P) (by linarith) (by linarith)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ)≠0)] using hh
  obtain ⟨j,hj,hwj⟩ : ∃ j∈ds, InWay j P := by
    by_contra hn
    push Not at hn
    exact hnot (fun j hj => not_inWay_iff.mp (hn j hj))
  rcases isMove_step ds P with hfix | ⟨x,hx,hwx,heq,hmax⟩
  · exact (hfix.1 j hj hwj).elim
  · exact ⟨x,hx,hwx,Or.inr ⟨x,hx,hwx,rfl,by simpa only [heq] using hmax⟩⟩

/-- Given the complete actual C→D→E prefix and an actual b selection E→F,
resolve the remaining selectors. The return case uses the accepted 7f<3c
adapter; all equal-time ties remain in the stated actual max branches. -/
theorem b_selected_at_E_clear_c_forces_outsider
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    {b c f B C D E F : ℝ} (hb : 0<b) (hc : 0<c) (hf : 0<f)
    (hb19 : 19<b) (hc19 : 19/3<c) (hcb : 3*c<b)
    (hwcB : InWay c B) (hC : C=nextOpening c B)
    (hwbC : InWay b C) (hD : D=nextOpening b C)
    (hwfD : InWay f D) (hE : E=nextOpening f D)
    (hfreshC : ¬InWay f C) (hclearcE : ¬InWay c E)
    (hwbE : InWay b E) (hmEF : IsMove ds E F) (hF : F=nextOpening b E)
    (hElo : 1/8<E) (hEhi : E<1/3) :
    OutsiderAt ds b c f F ∨
      (InWay c F ∧ ∃ G, G=nextOpening c F ∧
        IsMove ds F G ∧
        (OutsiderAt ds b c f G ∨
          ∃ H, H=nextOpening b G ∧ IsMove ds G H ∧ OutsiderAt ds b c f H)) := by
  have hBclearF : ¬InWay b F := by rw [hF]; exact not_inWay_at_nextOpening hb
  have h3fb : 3*f<b := by
    obtain ⟨N,hN⟩ := exists_near_int hwbC
    have hphase : b*D=(N:ℝ)+1/8 := by rw [hD,nextOpening_eq hN]; field_simp
    have hDE : D<E := by rw [hE]; exact lt_nextOpening hf hwfD
    have hreturn := active_after_own_exit hb hphase hDE hwbE
    have hfd : f*(E-D)<1/4 := by rw [hE]; exact (opening_gap hf hwfD).2
    by_contra hn
    have hbad : b≤3*f := le_of_not_gt hn
    have hm := mul_le_mul_of_nonneg_right hbad (sub_nonneg.mpr hDE.le)
    nlinarith
  have hFgap : f*(F-E)<1/12 := by
    have hratio : f/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [h3fb])
    have hBopen := opening_gap hb hwbE
    have hBFgap : b*(F-E)<1/4 := by rw [hF]; exact hBopen.2
    have hprod := mul_lt_mul_of_pos_left hBFgap (show 0<f/b by positivity)
    have hmul : (f/b)*(b*(F-E))=f*(F-E) := by field_simp [hb.ne'] <;> ring
    rw [hmul] at hprod
    nlinarith
  obtain ⟨N,hN⟩ := exists_near_int hwfD
  have hphaseF : f*E=(N:ℝ)+1/8 := by rw [hE,nextOpening_eq hN]; field_simp
  have hEFtime : E<F := by rw [hF]; exact lt_nextOpening hb hwbE
  have hclearfF : ¬InWay f F := clear_from_opening hphaseF hf.le hEFtime.le (by linarith [hFgap])
  have hFlo : 1/8<F := hElo.trans hEFtime
  have hFhi : F<79/228 := by
    have hsmall : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
    have hBopen := opening_gap hb hwbE
    have hBFgap : b*(F-E)<1/4 := by rw [hF]; exact hBopen.2
    have hgap' : F-E<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by nlinarith [hBFgap])
    linarith [hEhi]
  have h1clearF := anchor_clear hFlo (by linarith [hFhi])
  by_cases hcF : InWay c F
  · have hratio := actual_event_ratios hb hc hf hwcB hC hwbC hD hwfD hE
      hwbE hF hcF hcb hfreshC hclearcE
    have h7fc : 7*f<3*c := hratio.1
    have h3fc : 3*f<b := hratio.2.1
    have hstepF := actual_step_at_no_first_clear hno hFlo (by linarith [hFhi])
    obtain ⟨q,hq,hwq,hmq⟩ := hstepF
    have hqnotb : q≠b := by intro he; subst q; exact hBclearF hwq
    have hqnotf : q≠f := by intro he; subst q; exact hclearfF hwq
    have hqnot1 : q≠1 := by intro he; subst q; exact h1clearF hwq
    by_cases hqc : q=c
    · subst q
      let G := nextOpening c F
      have hFG : F<G := by dsimp [G]; exact lt_nextOpening hc hcF
      have hgapC := opening_gap hc hcF
      have hratioFC : f/c<3/7 := (div_lt_iff₀ hc).2 (by nlinarith [h7fc])
      have hFGtravel : f*(G-F)<3/28 := by
        have hprod := mul_lt_mul_of_pos_left hgapC.2 (show 0<f/c by positivity)
        have hmul : (f/c)*(c*(G-F))=f*(G-F) := by field_simp [hc.ne'] <;> ring
        rw [hmul] at hprod
        nlinarith [hratioFC]
      have htotalG : f*(G-E)<23/84 := by
        rw [show G-E=(F-E)+(G-F) by ring]
        nlinarith [hFgap,hFGtravel]
      have hEG : E<G := hEFtime.trans hFG
      have hclearfG : ¬InWay f G := clear_from_opening hphaseF hf.le (le_of_lt hEG) (by linarith [htotalG])
      have hclearcG : ¬InWay c G := by dsimp [G]; exact not_inWay_at_nextOpening hc
      have hGlow : 1/8<G := by linarith [hFlo,hgapC.1]
      have hGhi : G<22/57 := by
        have hsmall : (1/4:ℝ)/c<3/76 := (div_lt_iff₀ hc).2 (by nlinarith [hc19])
        have hcFGgap : c*(G-F)<1/4 := by dsimp [G]; exact hgapC.2
        have hgap' : G-F<(1/4:ℝ)/c := (lt_div_iff₀ hc).2 (by nlinarith [hcFGgap])
        linarith [hFhi]
      have h1clearG := anchor_clear hGlow (by linarith [hGhi])
      by_cases hbG : InWay b G
      · have hstepG := actual_step_at_no_first_clear hno hGlow (by linarith [hGhi])
        obtain ⟨q2,hq2,hwq2,hmq2⟩ := hstepG
        have hq2notc : q2≠c := by intro he; subst q2; exact hclearcG hwq2
        have hq2notf : q2≠f := by intro he; subst q2; exact hclearfG hwq2
        have hq2not1 : q2≠1 := by intro he; subst q2; exact h1clearG hwq2
        by_cases hq2b : q2=b
        · subst q2
          let H := nextOpening b G
          have hGH : G<H := by dsimp [H]; exact lt_nextOpening hb hbG
          have hgapB2 := opening_gap hb hbG
          have hbGHgap : b*(H-G)<1/4 := by dsimp [H]; exact hgapB2.2
          have hcGapGH : c*(H-G)<1/12 := by
            have hratio : c/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hcb])
            have hprod := mul_lt_mul_of_pos_left hbGHgap (show 0<c/b by positivity)
            have hmul : (c/b)*(b*(H-G))=c*(H-G) := by field_simp [hb.ne'] <;> ring
            rw [hmul] at hprod
            nlinarith [hratio]
          obtain ⟨L,hL⟩ := exists_near_int hcF
          have hphaseG : c*G=(L:ℝ)+1/8 := by dsimp [G]; rw [nextOpening_eq hL]; field_simp
          have hclearcH : ¬InWay c H := clear_from_opening hphaseG hc.le (le_of_lt hGH) (by linarith [hcGapGH])
          have hratioFB : f/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [h3fc])
          have hfGapGH : f*(H-G)<1/12 := by
            have hprod := mul_lt_mul_of_pos_left hbGHgap (show 0<f/b by positivity)
            have hmul : (f/b)*(b*(H-G))=f*(H-G) := by field_simp [hb.ne'] <;> ring
            rw [hmul] at hprod
            nlinarith [hratioFB]
          have hfTotalH : f*(H-E)<23/84 + 1/12 := by
            rw [show H-E=(G-E)+(H-G) by ring]
            nlinarith [htotalG,hfGapGH]
          have hEH : E<H := hEFtime.trans (hFG.trans hGH)
          have hclearfH : ¬InWay f H := clear_from_opening hphaseF hf.le (le_of_lt hEH) (by linarith [hfTotalH])
          have hHlo : 1/8<H := by linarith [hElo,hEFtime,hFG,hGH]
          have hHhi : H<91/228 := by
            have hsmall : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
            have hgap' : H-G<(1/4:ℝ)/b := (lt_div_iff₀ hb).2 (by nlinarith [hbGHgap])
            linarith [hGhi]
          have h1clearH := anchor_clear hHlo (by linarith [hHhi])
          have hBclearH : ¬InWay b H := by dsimp [H]; exact not_inWay_at_nextOpening hb
          have hstepH := actual_step_at_no_first_clear hno hHlo (by linarith [hHhi])
          obtain ⟨x,hx,hwx,hmx⟩ := hstepH
          have hxnotb : x≠b := by intro he; subst x; exact hBclearH hwx
          have hxnotc : x≠c := by intro he; subst x; exact hclearcH hwx
          have hxnotf : x≠f := by intro he; subst x; exact hclearfH hwx
          have hxnot1 : x≠1 := by intro he; subst x; exact h1clearH hwx
          exact Or.inr ⟨hcF,⟨G,rfl,by simpa [G] using hmq,
            Or.inr ⟨H,rfl,by simpa [H] using hmq2,
              ⟨x,hx,hxnotb,hxnotc,hxnotf,hxnot1,hwx,hmx⟩⟩⟩⟩
        · have hq2notb : q2≠b := by intro he; exact hq2b he
          exact Or.inr ⟨hcF,⟨G,rfl,by simpa [G] using hmq,
            Or.inl ⟨q2,hq2,hq2notb,hq2notc,hq2notf,hq2not1,hwq2,hmq2⟩⟩⟩
      · have hstepG := actual_step_at_no_first_clear hno hGlow (by linarith [hGhi])
        obtain ⟨x,hx,hwx,hmx⟩ := hstepG
        have hxnotb : x≠b := by intro he; subst x; exact hbG hwx
        have hxnotc : x≠c := by intro he; subst x; exact hclearcG hwx
        have hxnotf : x≠f := by intro he; subst x; exact hclearfG hwx
        have hxnot1 : x≠1 := by intro he; subst x; exact h1clearG hwx
        exact Or.inr ⟨hcF,⟨G,rfl,by simpa [G] using hmq,
          Or.inl ⟨x,hx,hxnotb,hxnotc,hxnotf,hxnot1,hwx,hmx⟩⟩⟩
    · exact Or.inl ⟨q,hq,hqnotb,hqc,hqnotf,hqnot1,hwq,hmq⟩
  · -- c is clear at F: all four core readers are clear, so an actual outsider
    -- is selected by the no-first-clear premise.
    have hstepF := actual_step_at_no_first_clear hno hFlo (by linarith [hFhi])
    obtain ⟨x,hx,hwx,hmx⟩ := hstepF
    have hxnotb : x≠b := by intro he; subst x; exact hBclearF hwx
    have hxnotc : x≠c := by intro he; subst x; exact hcF hwx
    have hxnotf : x≠f := by intro he; subst x; exact hclearfF hwx
    have hxnot1 : x≠1 := by intro he; subst x; exact h1clearF hwx
    exact Or.inl ⟨x,hx,hxnotb,hxnotc,hxnotf,hxnot1,hwx,hmx⟩

#print axioms opening_gap
#print axioms active_after_own_exit
#print axioms clear_from_opening
#print axioms anchor_clear
#print axioms actual_step_at_no_first_clear
#print axioms b_selected_at_E_clear_c_forces_outsider
end N8Review.TailFreshClearAtESelectorDec3V4
