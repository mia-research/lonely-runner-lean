import TailFreshAtEGapRatioDec3V1
import TailFreshSlowReturnContinuationV2

set_option maxHeartbeats 800000

/-! Actual event adapter for the fresh-f@C / c-clear-at-E branch. The ratio
lemma is applied only after the opening and return gaps are tied to this
branch's own actual times. -/
namespace N8Review.TailFreshClearAtEContinuationDec3V1
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.TailFreshSlowReturnContinuation
open N8Review.TailFreshAtEGapRatioDec3V1

private theorem opening_gap {s U : ℝ} (hs : 0 < s) (hw : InWay s U) :
    0 < nextOpening s U - U ∧ s * (nextOpening s U - U) < 1/4 := by
  obtain ⟨J,hJ⟩ := exists_near_int hw
  have h := abs_lt.mp hJ
  have hopen : s * nextOpening s U = (J : ℝ) + 1/8 := by
    rw [nextOpening_eq hJ]
    field_simp
  exact ⟨sub_pos.mpr (lt_nextOpening hs hw), by
    rw [mul_sub, hopen]
    nlinarith [h.1]⟩

private theorem return_after_opening {s U V : ℝ} {K : ℤ}
    (hs : 0 < s) (hopen : s * U = (K : ℝ) + 1/8)
    (hUV : U < V) (hw : InWay s V) :
    3/4 < s * (V-U) := by
  obtain ⟨J,hJ⟩ := exists_near_int hw
  have h := abs_lt.mp hJ
  have hKJr : (K : ℝ) < (J : ℝ) := by
    have hinc : s*U < s*V := mul_lt_mul_of_pos_left hUV hs
    rw [hopen] at hinc
    nlinarith [h.2]
  have hKJ : K < J := by exact_mod_cast hKJr
  have hsucc : (K : ℝ)+1 ≤ (J : ℝ) := by
    exact_mod_cast (show K+1 ≤ J by omega)
  nlinarith [h.1, hsucc]

/-- Exact event translation for the b-selected E face. Here `C` is c's own
opening, `D` b's own opening, and `E` f's own opening. If b is still active
at E and c has returned by F, the actual gap decomposition forces the
replacement ratio. -/
theorem actual_rebound_ratios_from_prefix {ds : Finset ℝ}
    {b c f B C D E F : ℝ} {K : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hcb : 3*c < b)
    (hwbT : InWay b (1/8))
    (hB : B = nextOpening b (1/8))
    (hwcB : InWay c B)
    (hmTB : IsMove ds (1/8) B) (hmBC : IsMove ds B C)
    (hC : C = nextOpening c B)
    (hwbC : InWay b C)
    (hmCD : IsMove ds C D) (hD : D = nextOpening b C)
    (hwfD : InWay f D)
    (hmDE : IsMove ds D E) (hE : E = nextOpening f D)
    (hclearfC : ¬ InWay f C) (hclearcE : ¬ InWay c E)
    (hwbE : InWay b E)
    (hmEF : IsMove ds E F) (hF : F = nextOpening b E)
    (hwcF : InWay c F) :
    3*f < b ∧ 7*f < 3*c := by
  have hBC := opening_gap hc hwcB
  have hCD := opening_gap hb hwbC
  have hDE := opening_gap hf hwfD
  have hEF := opening_gap hb hwbE
  have hBCtime : B < C := by rw [hC]; exact lt_nextOpening hc hwcB
  have hCDtime : C < D := by rw [hD]; exact lt_nextOpening hb hwbC
  have hDEtime : D < E := by rw [hE]; exact lt_nextOpening hf hwfD
  have hEFtime : E < F := by rw [hF]; exact lt_nextOpening hb hwbE
  have hDphase : b*D = (K : ℝ)+1/8 := by
    rw [hD, nextOpening_eq (exists_near_int hwbC).choose_spec]
    field_simp
  have hbreturn : 3/4 < b*(E-D) := return_after_opening hb hDphase hDEtime.le hwbE
  have hfrexit : f*(E-D)<1/4 := by rw [hE]; exact (opening_gap hf hwfD).2
  have h3fb : 3*f < b := by
    by_contra hn
    have hbad : b ≤ 3*f := le_of_not_gt hn
    have hmul := mul_le_mul_of_nonneg_right hbad (sub_nonneg.mpr hDEtime.le)
    nlinarith
  have hcquarter : c*(F-E)<1/12 := by
    have hratio : c/b < 1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hcb])
    have hprod := mul_lt_mul_of_pos_left hEF.2 (show 0<c/b by positivity)
    have hmul : (c/b)*(b*(F-E))=c*(F-E) := by field_simp [hb.ne'] <;> ring
    rw [hmul] at hprod
    nlinarith [hprod]
  have hccap : c*(D-C)<1/12 := by
    have hratio : c/b < 1/3 := (div_lt_iff₀ hb).2 (by nlinarith [hcb])
    have hprod := mul_lt_mul_of_pos_left hCD.2 (show 0<c/b by positivity)
    have hmul : (c/b)*(b*(D-C))=c*(D-C) := by field_simp [hb.ne'] <;> ring
    rw [hmul] at hprod
    nlinarith [hprod]
  have hCphase : c*C = (K : ℝ)+1/8 := by
    obtain ⟨L,hL⟩ := exists_near_int hwcB
    have hphase : c*C=(L:ℝ)+1/8 := by rw [hC,nextOpening_eq hL]; field_simp
    -- The integer name K is reserved for b's opening witness; identify the
    -- c phase with a fresh integer below.
    exact hphase
  have hcReturn : 3/4 < c*(F-C) := by
    obtain ⟨L,hL⟩ := exists_near_int hwcB
    have hphase : c*C=(L:ℝ)+1/8 := by rw [hC,nextOpening_eq hL]; field_simp
    exact return_after_opening hc hphase (hBCtime.trans (hCDtime.trans (hDEtime.trans hEFtime))) hwcF
  have hu : 0 < D-C := sub_pos.mpr hCDtime
  have hd : 0 < E-D := sub_pos.mpr hDEtime
  have hv : 0 < F-E := sub_pos.mpr hEFtime
  have hsum : F-C = (D-C)+(E-D)+(F-E) := by ring
  have hratio := ratio_from_return_gaps hb? hc? hf? hcb hbreturn hfrexit
    (by rw [← hsum]; exact hcReturn) hccap hcquarter
  exact ⟨h3fb, hratio.1⟩

#print axioms opening_gap
#print axioms return_after_opening
#print axioms actual_rebound_ratios_from_prefix
end N8Review.TailFreshClearAtEContinuationDec3V1
