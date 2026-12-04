import Fresh.Cascade
import Fresh.Localisation
import TailThirdHandoverV2

set_option maxHeartbeats 800000

/-! First post-H continuation in the clear-at-G outsider branch. If the b
setter from G returns at J, the actual G→H→J selector word is the same
repeated-first mechanism as the accepted finite tail lemma: x must be slow
and must have a late, clear phase at G. No physical lift or full-core-clear
assumption is used. -/
namespace N8Review.TailFreshOutsiderRollingDec3V4
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves

private theorem captured_exit_data {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    ∃ N : ℤ, |s*U-(N:ℝ)|<1/8 ∧
      s*nextOpening s U=(N:ℝ)+1/8 ∧
      0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by
    rw [nextOpening_eq hN]
    field_simp
  have habs := abs_lt.mp hN
  exact ⟨N,hN,hopen,sub_pos.mpr (lt_nextOpening hs hw),by nlinarith [habs.1]⟩

private theorem recapture_past_exit {s U V : ℝ} (hs : 0<s) (hUV : U≤V)
    (N : ℤ) (hphase : s*U=(N:ℝ)+1/8) (hw : InWay s V) :
    3/4<s*(V-U) := by
  obtain ⟨M,hM⟩ := exists_near_int hw
  have habs := abs_lt.mp hM
  have hinc := mul_le_mul_of_nonneg_left hUV hs.le
  have hNMreal : (N:ℝ)<(M:ℝ) := by nlinarith [habs.2]
  have hNM : N<M := by exact_mod_cast hNMreal
  have hsucc : N+1≤M := by omega
  have hsuccR : (N:ℝ)+1≤(M:ℝ) := by exact_mod_cast hsucc
  nlinarith [habs.1,hsuccR]

private theorem actual_max_opening {ds : Finset ℝ} {P Q : ℝ}
    (hm : IsMove ds P Q) {s : ℝ} (hs : s∈ds) (hws : InWay s P) :
    nextOpening s P≤Q := by
  rcases hm with hfix | ⟨d,hd,hwd,heq,hmax⟩
  · exact (hfix.1 s hs hws).elim
  · exact hmax s hs hws

private theorem actual_step_at_no_first_clear {ds : Finset ℝ}
    (hno : NoFirstClear ds) {P : ℝ} (hlo : 1/8<P) (hhi : P<7/8) :
    ∃ q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P) := by
  have hnot : ¬LonelyAt ds P := by
    have hh := hno (8*P) (by linarith) (by linarith)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ)≠0)] using hh
  obtain ⟨j,hj,hwj⟩ : ∃ j∈ds, InWay j P := by
    by_contra hn
    push Not at hn
    exact hnot (fun j hj => not_inWay_iff.mp (hn j hj))
  rcases isMove_step ds P with hfix | ⟨q,hq,hwq,heq,hmax⟩
  · exact (hfix.1 j hj hwj).elim
  · exact ⟨q,hq,hwq,Or.inr ⟨q,hq,hwq,rfl,by simpa only [heq] using hmax⟩⟩

/-- In the clear-at-G/active-at-H branch, if b returns at J, the actual
max-selected word G→H(b)→J(x) forces the exact repeated-first signature.
At J, x has just opened and is clear; the local endpoint bound plus
NoFirstClear then forces the next actual maximum-selected reader q. Since b
is active at J, that actual selector satisfies the weak maximum comparison
`nextOpening(b,J) ≤ nextOpening(q,J)`, with ties retained. -/
theorem b_return_at_J_forces_late_x_and_next_move
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    {b x G H J : ℝ} (hb : 0<b) (hx : 0<x) (hxlower : 1 ≤ x)
    (hbmem : b∈ds) (hxmem : x∈ds)
    (hwBG : InWay b G) (hmGH : IsMove ds G H) (hH : H=nextOpening b G)
    (hwxH : InWay x H) (hmHJ : IsMove ds H J) (hJ : J=nextOpening x H)
    (hwBJ : InWay b J) (hHlo : 1/8<H) (hHhi : H<91/228) :
    3*x<b ∧ ¬InWay x G ∧
      (∃ K : ℤ, (K:ℝ)+19/24<x*G ∧ x*G≤(K:ℝ)+7/8 ∧
        |x*H-((K:ℝ)+1)|<1/8) ∧
      ¬InWay x J ∧ ¬InWay 1 J ∧
      ∃ q∈ds, q≠x ∧ q≠1 ∧ InWay q J ∧
        IsMove ds J (nextOpening q J) ∧ nextOpening b J≤nextOpening q J := by
  obtain ⟨N,hN,hbH,hBG,hBGgap⟩ := captured_exit_data hb hwBG
  obtain ⟨L,hL,hxJ,hHJ,hxHJgap⟩ := captured_exit_data hx hwxH
  have hHtime : G<H := by rw [hH]; exact lt_nextOpening hb hwBG
  have hJtime : H<J := by rw [hJ]; exact lt_nextOpening hx hwxH
  have hBGprod : b*(H-G)<1/4 := by rw [hH]; exact hBGgap
  have hxJgap : x*(J-H)<1/4 := by rw [hJ]; exact hxHJgap
  have hrecap := recapture_past_exit hb hJtime.le N (by rw [hH]; exact hbH) hwBJ
  have hslow : 3*x<b := by
    by_contra hn
    have hmul := mul_le_mul_of_nonneg_right (le_of_not_gt hn)
      (sub_nonneg.mpr hJtime.le)
    nlinarith [hrecap,hxJgap]
  have hratio : x/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hslow])
  have hdelta : x*(H-G)<1/12 := by
    have hprod := mul_lt_mul_of_pos_left hBGprod (show 0<x/b by positivity)
    have hmul : (x/b)*(b*(H-G))=x*(H-G) := by field_simp [hb.ne'] <;> ring
    rw [hmul] at hprod
    nlinarith [hratio]
  have hphaseGlo : (L:ℝ)-5/24<x*G := by
    have hphaseH := abs_lt.mp hL
    have hsum : x*H=x*G+x*(H-G) := by ring
    nlinarith [hphaseH.1,hdelta,hsum]
  have hphaseGhi : x*G≤(L:ℝ)-1/8 := by
    by_contra hn
    have hlo : (L:ℝ)-1/8<x*G := lt_of_not_ge hn
    have hphaseH := abs_lt.mp hL
    have hltGH := mul_pos hx (sub_pos.mpr hHtime)
    have hhi : x*G<(L:ℝ)+1/8 := by nlinarith [hphaseH.2,hltGH]
    have hwG : InWay x G := by
      apply lt_of_le_of_lt (Fresh.Cascade.distInt_le (x*G) L)
      rw [abs_lt]
      constructor <;> linarith
    have hnear : |x*G-(L:ℝ)|<1/8 := by
      rw [abs_lt]
      constructor <;> linarith
    have hsame : nextOpening x G=J := by
      rw [nextOpening_eq hnear,hJ,nextOpening_eq hL]
    have hmax := actual_max_opening hmGH hxmem hwG
    rw [hsame] at hmax
    exact (not_le_of_gt hJtime) hmax
  have hxclearG : ¬InWay x G := by
    apply not_inWay_iff.mpr
    apply clear_of_window (L-1)
    · push_cast
      linarith [hphaseGlo]
    · push_cast
      linarith [hphaseGhi]
  have hJlo : 1/8<J := hHlo.trans hJtime
  have hxgap : x*(J-H)<1/4 := hxJgap
  have hJhi : J<7/8 := by
    have hJHgap : J-H<1/4 := by
      have hscale := mul_le_mul_of_nonneg_right hxlower (sub_nonneg.mpr hJtime.le)
      nlinarith [hscale,hxgap]
    nlinarith [hHhi,hJHgap]
  have hxclearJ : ¬InWay x J := by rw [hJ]; exact not_inWay_at_nextOpening hx
  have h1clearJ : ¬InWay 1 J := by
    apply not_inWay_iff.mpr
    have hwindow : (1/8:ℝ)≤distInt J := by
      apply clear_of_window (0:ℤ)
      · norm_num
        linarith
      · norm_num
        linarith
    simpa only [one_mul] using hwindow
  obtain ⟨q,hq,hwq,hmJ⟩ := actual_step_at_no_first_clear hno hJlo hJhi
  have hqneX : q≠x := by intro heq; subst q; exact hxclearJ hwq
  have hqne1 : q≠1 := by intro heq; subst q; exact h1clearJ hwq
  have hqmax : nextOpening b J≤nextOpening q J := by
    have hmax := actual_max_opening hmJ hbmem hwBJ
    exact hmax
  have hphaseLo : ((L-1:ℤ):ℝ)+19/24<x*G := by
    push_cast
    linarith [hphaseGlo]
  have hphaseHi : x*G≤((L-1:ℤ):ℝ)+7/8 := by
    push_cast
    linarith [hphaseGhi]
  have hphaseH0 : |x*H-(((L-1:ℤ):ℝ)+1)|<1/8 := by
    simpa only [Int.cast_sub,Int.cast_one,sub_add_cancel] using hL
  have hlate : ∃ K : ℤ, (K:ℝ)+19/24<x*G ∧ x*G≤(K:ℝ)+7/8 ∧
      |x*H-((K:ℝ)+1)|<1/8 := ⟨L-1,hphaseLo,hphaseHi,hphaseH0⟩
  have hnext : ∃ q∈ds, q≠x ∧ q≠1 ∧ InWay q J ∧
      IsMove ds J (nextOpening q J) ∧ nextOpening b J≤nextOpening q J :=
    ⟨q,hq,hqneX,hqne1,hwq,hmJ,hqmax⟩
  exact ⟨hslow,hxclearG,hlate,hxclearJ,h1clearJ,hnext⟩

#print axioms captured_exit_data
#print axioms recapture_past_exit
#print axioms actual_max_opening
#print axioms actual_step_at_no_first_clear
#print axioms b_return_at_J_forces_late_x_and_next_move
end N8Review.TailFreshOutsiderRollingDec3V4
