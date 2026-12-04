import TailReturningBRollingDec3V4
import TailFreshOutsiderRollingDec3EntryV4

set_option maxHeartbeats 800000

/-! Actual selector continuation when the maximum-selected reader at J is
b. The previous accepted entry supplies the local b,c,f,x ratios; the actual
J→K b opening then separates immediate old-reader returns from genuinely
fresh c/f entries. -/
namespace N8Review.TailReturningBRollingDec3EntryCoreV1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ComparableTailFirstMoves
open N8Review.TailReturningBRollingDec3V4

private theorem own_opening_data {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0<nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by
    rw [nextOpening_eq hN]
    field_simp
  constructor
  · exact sub_pos.mpr (lt_nextOpening hs hw)
  · rw [mul_sub,hopen]
    nlinarith [habs.1]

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

/-- The J selector b returns at K. At K the old readers c,f either clear
from their actual activity at J, or if they were clear at J and return at K,
they lie on the exact short fresh-entry face. The actual K selector is
forced, and is a genuinely new reader if both named readers clear there. -/
theorem actual_b_selector_at_J_continues_to_K
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u ∈ ds → (1 : ℝ) ≤ u)
    {b c f x H J K : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds)
    (hb19 : 19<b) (hcRatio : 3*c<b) (hfRatio : 7*f<3*c)
    (hxRatio : 3*x<b)
    (hwxH : InWay x H) (hJ : J=nextOpening x H)
    (hHlo : 1/8<H) (hHhi : H<91/228)
    (hwbJ : InWay b J) (hK : K=nextOpening b J)
    (hmJK : IsMove ds J K) :
    1/8<K ∧ K<7/8 ∧ ¬InWay b K ∧ ¬InWay x K ∧ ¬InWay 1 K ∧
      (¬InWay c K ∨ ∃ n : ℤ,
        (n:ℝ)-1/8-c*(K-J)<c*J ∧ c*J≤(n:ℝ)-1/8 ∧
          |c*K-(n:ℝ)|<1/8) ∧
      (¬InWay f K ∨ ∃ n : ℤ,
        (n:ℝ)-1/8-f*(K-J)<f*J ∧ f*J≤(n:ℝ)-1/8 ∧
          |f*K-(n:ℝ)|<1/8) ∧
      ∃ q∈ds, InWay q K ∧ IsMove ds K (nextOpening q K) ∧
        ((¬InWay c K ∧ ¬InWay f K) →
          q≠1 ∧ q≠b ∧ q≠x ∧ q≠c ∧ q≠f) := by
  have hb : 0<b := by linarith [hmin b hbmem]
  have hc : 0<c := by linarith [hmin c hcmem]
  have hf : 0<f := by linarith [hmin f hfmem]
  have hx : 0<x := by linarith [hmin x hxmem]
  have hxlower : 1≤x := hmin x hxmem
  have hJtime : H<J := by rw [hJ]; exact lt_nextOpening hx hwxH
  have hxJgap := own_opening_data hx hwxH
  have hJlo : 1/8<J := hHlo.trans hJtime
  have hJgap : J-H<1/4 := by
    have hscale := mul_le_mul_of_nonneg_right hxlower (sub_nonneg.mpr hJtime.le)
    rw [hJ] at hscale
    nlinarith [hxJgap.2]
  have hJhi : J<37/57 := by norm_num at *; linarith [hHhi,hJgap]
  have hbJgap := own_opening_data hb hwbJ
  have hKtime : J<K := by rw [hK]; exact lt_nextOpening hb hwbJ
  have hbDelta : b*(K-J)<1/4 := by rw [hK]; exact hbJgap.2
  have hsmallB : (1/4:ℝ)/b<1/76 := (div_lt_iff₀ hb).2 (by nlinarith [hb19])
  have hKgap' : K-J<(1/4:ℝ)/b :=
    (lt_div_iff₀ hb).2 (by simpa only [mul_comm] using hbDelta)
  have hKgap : K-J<1/76 := lt_trans hKgap' hsmallB
  have hKhi : K<7/8 := by norm_num at *; linarith [hJhi,hKgap]
  have hKlo : 1/8<K := hJlo.trans hKtime
  have hbclearK : ¬InWay b K := by rw [hK]; exact not_inWay_at_nextOpening hb
  have hxclearK := x_stays_clear_at_returning_b hb hx hxRatio hwxH hJ hwbJ hK
  have h1clearK : ¬InWay 1 K := by
    apply not_inWay_iff.mpr
    apply clear_of_window (0:ℤ)
    · norm_num
      linarith [hKlo]
    · norm_num
      linarith [hKhi]
  have hbprod : b*(K-J)<1/4 := hbDelta
  have hcratio : c/b<1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hcRatio])
  have hfratio : f/b<1/7 := (div_lt_iff₀ hb).2 (by nlinarith [hfRatio,hcRatio])
  have hcTravel : c*(K-J)<1/12 := by
    have hbdpos : 0<b*(K-J) := mul_pos hb (sub_pos.mpr hKtime)
    have hp1 := mul_lt_mul_of_pos_right hcratio hbdpos
    have hp2 : (1/3:ℝ)*(b*(K-J))<1/12 := by
      have hp := mul_lt_mul_of_pos_left hbprod (by norm_num : (0:ℝ)<1/3)
      nlinarith
    have hmul : (c/b)*(b*(K-J))=c*(K-J) := by field_simp [hb.ne'] <;> ring
    rw [hmul] at hp1
    linarith
  have hfTravel : f*(K-J)<1/28 := by
    have hbdpos : 0<b*(K-J) := mul_pos hb (sub_pos.mpr hKtime)
    have hp1 := mul_lt_mul_of_pos_right hfratio hbdpos
    have hp2 : (1/7:ℝ)*(b*(K-J))<1/28 := by
      have hp := mul_lt_mul_of_pos_left hbprod (by norm_num : (0:ℝ)<1/7)
      nlinarith
    have hmul : (f/b)*(b*(K-J))=f*(K-J) := by field_simp [hb.ne'] <;> ring
    rw [hmul] at hp1
    linarith
  have hcProfile : ¬InWay c K ∨ ∃ n : ℤ,
      (n:ℝ)-1/8-c*(K-J)<c*J ∧ c*J≤(n:ℝ)-1/8 ∧
        |c*K-(n:ℝ)|<1/8 := by
    by_cases hcJ : InWay c J
    · exact Or.inl (active_reader_at_J_clears_at_K hb hc hcmem (by nlinarith [hcRatio])
        hwbJ hcJ hmJK hK)
    · by_cases hcK : InWay c K
      · obtain ⟨n,hnlo,hnhi,hphase⟩ := clear_reader_fresh_face hc hKtime
          (by linarith [hcTravel]) hcJ hcK
        exact Or.inr ⟨n,hnlo,hnhi,hphase⟩
      · exact Or.inl hcK
  have hfProfile : ¬InWay f K ∨ ∃ n : ℤ,
      (n:ℝ)-1/8-f*(K-J)<f*J ∧ f*J≤(n:ℝ)-1/8 ∧
        |f*K-(n:ℝ)|<1/8 := by
    by_cases hfJ : InWay f J
    · have hflo : f<3*b := by nlinarith [hfRatio,hcRatio,hb]
      exact Or.inl (active_reader_at_J_clears_at_K hb hf hfmem hflo
        hwbJ hfJ hmJK hK)
    · by_cases hfK : InWay f K
      · obtain ⟨n,hnlo,hnhi,hphase⟩ := clear_reader_fresh_face hf hKtime
          (by linarith [hfTravel]) hfJ hfK
        exact Or.inr ⟨n,hnlo,hnhi,hphase⟩
      · exact Or.inl hfK
  obtain ⟨q,hq,hwq,hmq⟩ := actual_step_at_no_first_clear hno hKlo hKhi
  have houtsider : ¬InWay c K → ¬InWay f K →
      q≠1 ∧ q≠b ∧ q≠x ∧ q≠c ∧ q≠f := by
    intro hcK hfK
    have hq1 : q≠1 := by intro he; subst q; exact h1clearK hwq
    have hqb : q≠b := by intro he; subst q; exact hbclearK hwq
    have hqx : q≠x := by intro he; subst q; exact hxclearK hwq
    have hqc : q≠c := by intro he; subst q; exact hcK hwq
    have hqf : q≠f := by intro he; subst q; exact hfK hwq
    exact ⟨hq1,hqb,hqx,hqc,hqf⟩
  refine ⟨hKlo,hKhi,hbclearK,hxclearK,h1clearK,hcProfile,hfProfile,
    q,hq,hwq,hmq,?_⟩
  rintro ⟨hcclear,hfclear⟩
  exact houtsider hcclear hfclear

#print axioms actual_step_at_no_first_clear
#print axioms own_opening_data
#print axioms actual_b_selector_at_J_continues_to_K
end N8Review.TailReturningBRollingDec3EntryCoreV1
