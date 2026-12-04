import TailThirdHandoverV2

set_option maxHeartbeats 800000

/-! Exact continuation facts for a c/f return at K from its earlier own
opening. These specialize the paid own-opening return argument to the actual
H→J(x)→K(b) history; the source event adapter supplies the displayed phase
and gap bounds from the b,c,b,f,b,c,b trace. -/
namespace N8Review.TailKFreshReaderRollingDec3V1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailThirdHandover

/-- Paid own-opening return arithmetic: after phase N+1/8, any later return
requires more than 3/4 of that reader's own period. -/
private theorem own_opening_return {s U V : ℝ} {N : ℤ}
    (hs : 0<s) (hUV : U<V) (hphase : s*U=(N:ℝ)+1/8)
    (hreturn : InWay s V) : 3/4<s*(V-U) := by
  obtain ⟨M,hM⟩ := exists_near_int hreturn
  have hMabs := abs_lt.mp hM
  have hMV : (N:ℝ)<(M:ℝ) := by
    have htime := mul_lt_mul_of_pos_left hUV hs
    nlinarith [hMabs.2,hphase]
  have hNM : N<M := by exact_mod_cast hMV
  have hMnat : N+1≤M := by omega
  have hMnatR : (N:ℝ)+1≤(M:ℝ) := by exact_mod_cast hMnat
  have hleft : (N:ℝ)+7/8<s*V := by nlinarith [hMabs.1,hMnatR]
  rw [mul_sub,hphase]
  linarith

/-- Full-history gap bounds at the fresh K return force speed separation
from x. `cGapGH`, `fGapEH`, `cGapJK`, and `fGapJK` are the exact gaps from
c's G opening, f's E opening, and the actual b-openings H/K; `xGapHJ` is x's
own H→J opening. -/
theorem actual_fresh_return_speed_separation
    {c f x E G H J K : ℝ} {Nc Nf : ℤ}
    (hc : 0<c) (hf : 0<f) (hx : 0<x)
    (hEG : E<H) (hGH : G<H) (hHJ : H<J) (hJK : J<K)
    (hcGphase : c*G=(Nc:ℝ)+1/8)
    (hfEphase : f*E=(Nf:ℝ)+1/8)
    (hcGapGH : c*(H-G)<1/12)
    (hfGapEH : f*(H-E)<5/28)
    (hcGapJK : c*(K-J)<1/12)
    (hfGapJK : f*(K-J)<1/28)
    (hxGapHJ : x*(J-H)<1/4)
    (hcActiveK : InWay c K) (hfActiveK : InWay f K) :
    7*x<3*c ∧ 15*x<7*f := by
  have hcReturn := own_opening_return hc (lt_trans hGH (lt_trans hHJ hJK)) hcGphase hcActiveK
  have hfReturn := own_opening_return hf (lt_trans hEG (lt_trans hHJ hJK)) hfEphase hfActiveK
  have hsumC : K-G=(H-G)+(J-H)+(K-J) := by ring
  have hsumF : K-E=(H-E)+(J-H)+(K-J) := by ring
  have hcTravelHJ : 7/12<c*(J-H) := by nlinarith [hcReturn,hcGapGH,hcGapJK,hsumC]
  have hfTravelHJ : 15/28<f*(J-H) := by nlinarith [hfReturn,hfGapEH,hfGapJK,hsumF]
  have htime : 0<J-H := sub_pos.mpr hHJ
  have hcCross : (7*x)*(J-H)<(3*c)*(J-H) := by nlinarith [hcTravelHJ,hxGapHJ]
  have hfCross : (15*x)*(J-H)<(7*f)*(J-H) := by nlinarith [hfTravelHJ,hxGapHJ]
  have hcRatio : 7*x<3*c := by
    by_contra hn
    have hle : 3*c≤7*x := le_of_not_gt hn
    have hmul := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr htime.le)
    nlinarith [hcCross]
  have hfRatio : 15*x<7*f := by
    by_contra hn
    have hle : 7*f≤15*x := le_of_not_gt hn
    have hmul := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr htime.le)
    nlinarith [hfCross]
  exact ⟨hcRatio,hfRatio⟩

/-- At an actual maximum-selected K step, every active c/f reader's opening
is no later than the selected reader's. The weak inequalities retain ties. -/
theorem actual_K_max_compares_active_readers {ds : Finset ℝ} {q c f K : ℝ}
    (hm : IsMove ds K (nextOpening q K))
    (hq : q∈ds) (hwq : InWay q K)
    (hc : c∈ds) (hwc : InWay c K)
    (hf : f∈ds) (hwf : InWay f K) :
    nextOpening c K≤nextOpening q K ∧ nextOpening f K≤nextOpening q K := by
  rcases hm with hfix | ⟨d,hd,hwd,heq,hmax⟩
  · exact (hfix.1 q hq hwq).elim
  · exact ⟨hmax c hc hwc,hmax f hf hwf⟩

/-- If c is selected at K while f is also active, f must clear by c's actual
opening. Otherwise the paid returned-second law would force 3c<f, contrary
to the incoming actual ratio 7f<3c. -/
theorem c_selected_excludes_f_at_c_opening {ds : Finset ℝ} {c f K : ℝ}
    (hc : 0<c) (hf : 0<f) (hfmem : f∈ds)
    (hfc : 7*f<3*c) (hwc : InWay c K) (hwf : InWay f K)
    (hm : IsMove ds K (nextOpening c K)) :
    ¬InWay f (nextOpening c K) := by
  intro hreturn
  have hfast := returned_second_excludes_first hc hf hfmem hwc hwf hm hreturn
  linarith [hfast.1,hfc]

/-- If f is selected while c is active, either c clears at f's opening or
its actual return forces the strict faster face 3f<c. This preserves the
boundary/tie distinction at c=3f. -/
theorem f_selected_splits_c_at_f_opening {ds : Finset ℝ} {c f K : ℝ}
    (hc : 0<c) (hf : 0<f) (hcmem : c∈ds)
    (hwf : InWay f K) (hwc : InWay c K)
    (hm : IsMove ds K (nextOpening f K)) :
    ¬InWay c (nextOpening f K) ∨ 3*f<c := by
  by_cases hclear : ¬InWay c (nextOpening f K)
  · exact Or.inl hclear
  · have hfast := returned_second_excludes_first hf hc hcmem hwf hwc hm (Classical.not_not.mp hclear)
    exact Or.inr hfast.1

#print axioms own_opening_return
#print axioms actual_fresh_return_speed_separation
#print axioms actual_K_max_compares_active_readers
#print axioms c_selected_excludes_f_at_c_opening
#print axioms f_selected_splits_c_at_f_opening
end N8Review.TailKFreshReaderRollingDec3V1
