import ClaudeTailKFReturnDec4JoinV2
import ClaudeTailFreshYRecaptureDec4JoinV3
import ZCodeTailKOneActiveDec4CoreV2

set_option maxHeartbeats 800000

/-! Discharge retained numeric guards on the actual f-selected-K,
 c-return-at-L branch. This adapter derives the retained speed floors and E window from the
incoming opening/return history before invoking the existing join. In
particular it does not use the bounded-window selector to prove its own
window premise; the result remains scoped to this named actual prefix.
V3: `hwcL : InWay c L` is normalized along `hL` before the returned-second law; V2 stays as checked. -/
namespace N8Review.TailFSelectedRecaptureAdapterDec4V3
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.ZCodeTailKOneActiveDec4CoreV2
open N8Review.ClaudeTailKFReturnDec4JoinV2
open N8Review.TailFreshAtEGapRatioDec3V3
open N8Review.ComparableTailFirstMoves
open N8Review.TailThirdHandover
open N8Review.ClaudeTailFreshYRecaptureDec4JoinV3

private theorem first_opening_bound {b : ℝ} (hb : 1≤b)
    (hw : InWay b (1/8)) : nextOpening b (1/8)<9/56 := by
  have hp : 0<b := by linarith
  obtain ⟨J,hJ⟩ := exists_near_int hw
  have hj := abs_lt.mp hJ
  have hJpos : (0:ℝ)<(J:ℝ) := by nlinarith only [hj.2,hb]
  have hJi : (1:ℤ)≤J := by exact_mod_cast hJpos
  have hJr : (1:ℝ)≤(J:ℝ) := by exact_mod_cast hJi
  rw [nextOpening_eq hJ, div_lt_iff₀ hp]
  nlinarith only [hj.1,hJr,hb]

/-- The first c return after b's own B opening gives `3c<b` from the
paid own-opening return law. This is the exact branch analogue of the
private `repeated_first_late_fresh` calculation in TailThirdHandoverV2. -/
private theorem first_b_return_ratio {ds : Finset ℝ} {b c B C : ℝ}
    (hb : 0<b) (hc : 0<c) (hcmem : c∈ds)
    (hwB : InWay b (1/8)) (hB : B=nextOpening b (1/8))
    (hwcB : InWay c B) (hC : C=nextOpening c B)
    (hwbC : InWay b C) : 3*c<b := by
  obtain ⟨_,hbphase,_,_⟩ := own_opening_phase hb hwB hB
  obtain ⟨_,_,hBC,hcBC⟩ := own_opening_phase hc hwcB hC
  have hreturn := own_opening_return hb hBC hbphase hwbC
  by_contra hn
  have hle : b≤3*c := le_of_not_gt hn
  have hmul := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hBC.le)
  nlinarith only [hmul,hcBC,hreturn]

/-- Raw actual-prefix adapter for the f-selected K / c-return-at-L and c-recapture word.
It removes the retained `19<b`, `19/3<c`, `3c<b`, and `1/8<E<1/3`
inputs: those are derived from b's actual first opening and return, f's
actual K return of c, and the actual D→E opening chronology. It exposes its derived numeric/distinctness facts and feeds them to the accepted c-recapture join, retaining each supplied move witness. -/
theorem actual_prefix_f_selected_c_recapture_discharge
    {ds : Finset ℝ} (hno : NoFirstClear ds)
    (hmin : ∀ (u : ℝ), u∈ds → (1:ℝ)≤u)
    {b c f x y B C D E F G H J K L M N P : ℝ}
    (hbmem : b∈ds) (hcmem : c∈ds) (hfmem : f∈ds) (hxmem : x∈ds) (hymem : y∈ds)
    (hwB : InWay b (1/8)) (hB : B=nextOpening b (1/8))
    (hmTB : IsMove ds (1/8) B)
    (hwcB : InWay c B) (hC : C=nextOpening c B)
    (hwbC : InWay b C) (hD : D=nextOpening b C)
    (hwfD : InWay f D) (hE : E=nextOpening f D) (hmDE : IsMove ds D E)
    (hwbE : InWay b E) (hF : F=nextOpening b E) (hmEF : IsMove ds E F)
    (hwcF : InWay c F)
    (hfreshC : ¬InWay f C) (hclearcE : ¬InWay c E)
    (hG : G=nextOpening c F) (hmFG : IsMove ds F G)
    (hwBG : InWay b G) (hH : H=nextOpening b G) (hmGH : IsMove ds G H)
    (hwxH : InWay x H) (hJ : J=nextOpening x H) (hmHJ : IsMove ds H J)
    (hwBJ : InWay b J) (hK : K=nextOpening b J) (hmJK : IsMove ds J K)
    (hcK : InWay c K) (hfK : InWay f K)
    (hmKL : IsMove ds K (nextOpening f K))
    (hL : L=nextOpening f K) (hwcL : InWay c L)
    (hM : M=nextOpening c L) (hwbM : InWay b M)
    (hN : N=nextOpening b M) (hwyN : InWay y N)
    (hP : P=nextOpening y N)
    (hmLM : IsMove ds L M) (hmMN : IsMove ds M N) (hmNP : IsMove ds N P)
    (hwcP : InWay c P) (hmP : IsMove ds P (nextOpening c P)) :
    ((19:ℝ)<b ∧ (19:ℝ)/3<c ∧ 3*c<b ∧ (1:ℝ)/8<E ∧ E<1/3 ∧
      x≠b ∧ x≠c ∧ x≠f ∧ x≠1) ∧
    (IsMove ds L M ∧ IsMove ds M N ∧ IsMove ds N P ∧
      7*f<3*c ∧ 3*x<b ∧ 15*x<7*f ∧
      ∃ R : ℝ, ∃ nc mc : ℤ, R=nextOpening c P ∧ IsMove ds P R ∧ P<R ∧
        R-P<7/180 ∧ 1/8<P ∧
        R<2869/4332+7/60+7/180+1/76+1/4+7/180 ∧
        c*M=(nc:ℝ)+1/8 ∧ c*R=(mc:ℝ)+1/8 ∧ (nc:ℝ)+1≤(mc:ℝ) ∧
        3/4<c*(P-M) ∧ 8*y<3*c ∧ y*(R-P)<3/32 ∧
        ¬InWay c R ∧ ¬InWay y R ∧
        (InWay f P → ¬InWay f R) ∧ (InWay x P → ¬InWay x R) ∧
        ((1:ℝ)∈ds → ¬InWay 1 P) ∧
        (¬InWay f P → InWay f R → ∃ k : ℤ, (k:ℝ)-1/8-1/12<f*P ∧ f*P≤(k:ℝ)-1/8) ∧
        (¬InWay x P → InWay x R → ∃ k : ℤ, (k:ℝ)-1/8-7/180<x*P ∧ x*P≤(k:ℝ)-1/8) ∧
        (¬InWay 1 P → InWay 1 R → P≤7/8 ∧ 7/8<R) ∧
        ((Fresh.Cascade.LonelyAt ds R ∧ 7/8≤R) ∨ ∃ r∈ds, InWay r R ∧
          IsMove ds R (nextOpening r R) ∧ r≠c ∧ r≠y ∧ (InWay r P → 3*c≤r))) := by
  have hb0 : 0<b := by linarith [hmin b hbmem]
  have hc0 : 0<c := by linarith [hmin c hcmem]
  have hf0 : 0<f := by linarith [hmin f hfmem]
  have hx1min : 1≤x := hmin x hxmem
  have hcb : 3*c<b := first_b_return_ratio hb0 hc0 hcmem hwB hB hwcB hC hwbC
  have hBfirst : B<9/56 := by rw [hB]; exact first_opening_bound (hmin b hbmem) hwB
  have hBC : B<C := by rw [hC]; exact lt_nextOpening hc0 hwcB
  have hCD : C<D := by rw [hD]; exact lt_nextOpening hb0 hwbC
  have hDE : D<E := by rw [hE]; exact lt_nextOpening hf0 hwfD
  have hratios := actual_event_ratios hb0 hc0 hf0 hwcB hC hwbC hD
    hwfD hE hwbE hF hwcF hcb hfreshC hclearcE
  have hsep := actual_history_f_active_K_separates_x hb0 hc0 hf0
    (by linarith [hx1min]) hcb hratios.1 hwfD hE hwbE hF hwcF hG
    hwBG hH hwxH hJ hwBJ hK hfK
  have hsepFloor : (15:ℝ)/7<f := by nlinarith only [hsep.2.1,hx1min]
  have hwcL' : InWay c (nextOpening f K) := by simpa only [hL] using hwcL
  have hret := returned_second_excludes_first hf0 hc0 hcmem hfK hcK hmKL hwcL'
  have hCFloor : (45:ℝ)/7<c := by nlinarith only [hsepFloor,hret.1]
  have hbFloor : (135:ℝ)/7<b := by nlinarith only [hCFloor,hcb]
  have hb19 : 19<b := by nlinarith only [hbFloor]
  have hc19 : (19:ℝ)/3<c := by nlinarith only [hCFloor]
  obtain ⟨_,hbBphase,hTB,hbTBgap⟩ := own_opening_phase hb0 hwB hB
  obtain ⟨_,hcCphase,hBCphase,hcBCgap⟩ := own_opening_phase hc0 hwcB hC
  obtain ⟨_,hbDphase,hCDphase,hbCDgap⟩ := own_opening_phase hb0 hwbC hD
  obtain ⟨_,hfEphase,hDEphase,hfDEgap⟩ := own_opening_phase hf0 hwfD hE
  have hCsmall : C-B<7/180 := by
    have hslow : (1:ℝ)/4<(7/180)*c := by nlinarith only [hCFloor]
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hc0.le
    nlinarith only [hm,hcBCgap,hslow]
  have hDsmall : D-C<7/540 := by
    have hslow : (1:ℝ)/4<(7/540)*b := by nlinarith only [hbFloor]
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hb0.le
    nlinarith only [hm,hbCDgap,hslow]
  have hEsmall : E-D<7/60 := by
    have hslow : (1:ℝ)/4<(7/60)*f := by nlinarith only [hsepFloor]
    by_contra hn
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hf0.le
    nlinarith only [hm,hfDEgap,hslow]
  have hElo : 1/8<E := by linarith only [hTB,hBC,hCD,hDE]
  have hsum : (9:ℝ)/56+7/180+7/540+7/60=2489/7560 := by norm_num
  have hEhi : E<1/3 := by
    have heq : E=B+(C-B)+(D-C)+(E-D) := by ring
    have hfrac : (2489:ℝ)/7560<1/3 := by norm_num
    linarith only [hBfirst,hCsmall,hDsmall,hEsmall,hsum,heq,hfrac]
  have hsepC := actual_history_c_active_K_separates_x hb0 hc0
    (by linarith only [hx1min]) hcb hwcF hG hwBG hH hwxH hJ hwBJ hK hcK
  have hHwindow := actual_H_window hb19 hc19 hElo hEhi hwbE hF hwcF hG hwBG hH
  have h1clearH : ¬InWay 1 H := one_clear_of_bounds hHwindow.1 (by linarith only [hHwindow.2])
  have hbclearH : ¬InWay b H := by rw [hH]; exact not_inWay_at_nextOpening hb0
  have hxb : x≠b := by intro heq; subst x; exact hbclearH hwxH
  have hxc : x≠c := by intro heq; subst x; exact hsepC.1 hwxH
  have hxf : x≠f := by intro heq; subst x; exact hsep.1 hwxH
  have hx1 : x≠1 := by intro heq; subst x; exact h1clearH hwxH
  have hrec := actual_prefix_c_recapture_join hno hmin
    hbmem hcmem hfmem hxmem hymem hxb hxc hxf hx1 hb19 hc19 hcb hElo hEhi
    hwcB hC hwbC hD hwfD hE hmDE hwbE hF hmEF hwcF hfreshC hclearcE
    hG hmFG hwBG hH hmGH hwxH hJ hmHJ hwBJ hK hmJK hcK hfK hmKL
    hL hwcL hM hwbM hN hwyN hP hmLM hmMN hmNP hwcP hmP
  exact ⟨⟨hb19,hc19,hcb,hElo,hEhi,hxb,hxc,hxf,hx1⟩, hrec⟩

#print axioms first_opening_bound
#print axioms first_b_return_ratio
#print axioms actual_prefix_f_selected_c_recapture_discharge
end N8Review.TailFSelectedRecaptureAdapterDec4V3
