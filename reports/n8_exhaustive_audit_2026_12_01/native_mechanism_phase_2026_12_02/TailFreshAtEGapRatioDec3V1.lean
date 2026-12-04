import TailFreshSlowReturnContinuationV7

/-! Exact algebra for the fresh-f@C / c-clear-at-E / b-selected-E branch.
This helper intentionally starts from event-gap facts, so it makes no claim
that the event hypotheses have already been discharged in a parent theorem. -/
namespace N8Review.TailFreshAtEGapRatioDec3V1

/-- Event gaps on D<C<E<F, with b active after its D-return, c captured at F,
and f's own exit at E force the replacement ratio. The strict endpoints are
preserved; this does not use `8*f < 3*c`. -/
theorem ratio_from_return_gaps {b c f : ℝ}
    {d u v : ℝ} (hd : 0 < d) (hcb : 3*c < b)
    (hbDE : 3/4 < b*d) (hfDE : f*d < 1/4)
    (hcCF : 3/4 < c*(u+d+v))
    (hcDC : c*u < 1/12) (hcFE : c*v < 1/12) :
    7*f < 3*c ∧ 3*f < b := by
  constructor
  · have hscaled : 7*f*d < 3*c*d := by nlinarith
    by_contra h
    have hbad : 3*c ≤ 7*f := le_of_not_gt h
    have hmul := mul_le_mul_of_nonneg_right hbad hd.le
    linarith
  · by_contra h
    have hbad : b ≤ 3*f := le_of_not_gt h
    have hmul := mul_le_mul_of_nonneg_right hbad hd.le
    nlinarith

#print axioms ratio_from_return_gaps
end N8Review.TailFreshAtEGapRatioDec3V1
