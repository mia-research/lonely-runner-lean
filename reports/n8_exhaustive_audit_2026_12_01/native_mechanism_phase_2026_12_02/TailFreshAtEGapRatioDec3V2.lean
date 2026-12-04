import TailFreshAtEGapRatioDec3V1

/-! Actual-event adapter for the exact ratio lemma. This version states the
chronology C < D < E < F: own exits C,D,E,F respectively for c,b,f,b. -/
namespace N8Review.TailFreshAtEGapRatioDec3V2
open Fresh Fresh.Cascade Fresh.Localisation

private theorem own_exit_gap {s U : ℝ} (hs : 0<s) (hw : InWay s U) :
    0 < nextOpening s U-U ∧ s*(nextOpening s U-U)<1/4 := by
  obtain ⟨N,hN⟩ := exists_near_int hw
  have habs := abs_lt.mp hN
  have hopen : s*nextOpening s U=(N:ℝ)+1/8 := by
    rw [nextOpening_eq hN]
    field_simp
  constructor
  · exact sub_pos.mpr (lt_nextOpening hs hw)
  · rw [mul_sub,hopen]
    nlinarith [habs.1]

/-- After an own opening, any later return has advanced by strictly more
than 3/4 of a lap. This permits any number of intervening laps. -/
private theorem active_after_own_exit {s C V : ℝ} {N : ℤ}
    (hs : 0<s) (hphase : s*C=(N:ℝ)+1/8) (hCV : C<V) (hway : InWay s V) :
    3/4 < s*(V-C) := by
  obtain ⟨M,hM⟩ := exists_near_int hway
  have habs := abs_lt.mp hM
  have hMgtR : (N:ℝ)<(M:ℝ) := by
    have hCV' := mul_lt_mul_of_pos_left hCV hs
    nlinarith [habs.2]
  have hMgt : N<M := by exact_mod_cast hMgtR
  have hMle : N+1≤M := Int.add_one_le_iff.mpr hMgt
  have hlo : (N:ℝ)+7/8 < s*V := by
    have h := habs.1
    have hm : (N:ℝ)+1≤(M:ℝ) := by exact_mod_cast hMle
    nlinarith
  rw [mul_sub]
  rw [hphase]
  linarith

/-- Actual event adapter for the fresh-f-at-C, c-clear-at-E branch when c is
active again at F. Assumptions enumerate the actual opening identities and
activity facts; an enclosing prefix theorem supplies hF from the actual b
maximum at E. The conclusion includes c's own-opening clearance at C. -/
theorem actual_event_ratios {b c f B C D E F : ℝ}
    (hb : 0<b) (hc : 0<c) (hf : 0<f)
    (hwcB : InWay c B) (hC : C=nextOpening c B)
    (hwbC : InWay b C) (hD : D=nextOpening b C)
    (hwfD : InWay f D) (hE : E=nextOpening f D)
    (hwbE : InWay b E) (hF : F=nextOpening b E)
    (hwcF : InWay c F) (hcb : 3*c<b)
    (hfreshC : ¬InWay f C) (hclearcE : ¬InWay c E) :
    7*f<3*c ∧ 3*f<b ∧ ¬InWay c C ∧ ¬InWay f C ∧ ¬InWay c E := by
  have hCD : C<D := by rw [hD]; exact lt_nextOpening hb hwbC
  have hDE : D<E := by rw [hE]; exact lt_nextOpening hf hwfD
  have hEF : E<F := by rw [hF]; exact lt_nextOpening hb hwbE
  have hCF : C<F := hCD.trans (hDE.trans hEF)
  have hGapB0 := own_exit_gap hb hwbC
  have hGapF0 := own_exit_gap hb hwbE
  have hGapf0 := own_exit_gap hf hwfD
  have hbDE : 3/4 < b*(E-D) := by
    obtain ⟨N,hN⟩ := exists_near_int hwbC
    have hphase : b*D=(N:ℝ)+1/8 := by rw [hD,nextOpening_eq hN]; field_simp
    exact active_after_own_exit hb hphase (hCD.trans hDE) hwbE
  have hfDE : f*(E-D)<1/4 := by
    rw [hE]
    exact hGapf0.2
  have hcCF0 : 3/4 < c*(F-C) := by
    obtain ⟨N,hN⟩ := exists_near_int hwcB
    have hphase : c*C=(N:ℝ)+1/8 := by rw [hC,nextOpening_eq hN]; field_simp
    exact active_after_own_exit hc hphase hCF hwcF
  have hcDC : c*(D-C)<1/12 := by
    have hDC : 0<D-C := sub_pos.mpr hCD
    have hmul := mul_lt_mul_of_pos_right hcb hDC
    have hbDC : b*(D-C)<1/4 := by rw [hD]; exact hGapB0.2
    nlinarith
  have hcFE : c*(F-E)<1/12 := by
    have hFE : 0<F-E := sub_pos.mpr hEF
    have hmul := mul_lt_mul_of_pos_right hcb hFE
    have hbFE : b*(F-E)<1/4 := by rw [hF]; exact hGapF0.2
    nlinarith
  have hcCF : 3/4 < c*((D-C)+(E-D)+(F-E)) := by
    have hsum : F-C=(D-C)+(E-D)+(F-E) := by ring
    rw [hsum] at hcCF0
    exact hcCF0
  have hd : 0<E-D := sub_pos.mpr hDE
  have hratio := N8Review.TailFreshAtEGapRatioDec3V1.ratio_from_return_gaps
    hd hcb hbDE hfDE hcCF hcDC hcFE
  have hcClearC : ¬InWay c C := by rw [hC]; exact not_inWay_at_nextOpening hc
  exact ⟨hratio.1,hratio.2,hcClearC,hfreshC,hclearcE⟩

#print axioms own_exit_gap
#print axioms active_after_own_exit
#print axioms actual_event_ratios
end N8Review.TailFreshAtEGapRatioDec3V2
