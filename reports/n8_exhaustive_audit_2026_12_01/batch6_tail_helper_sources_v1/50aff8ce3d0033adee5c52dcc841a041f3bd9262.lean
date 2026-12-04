import Fresh.Cascade
import Fresh.Localisation

namespace Fresh.CascadeBlockGaps

open Fresh.Cascade

/-- Every closed time interval of length `width` contains a joint clear instant. -/
def ClearGap (readings : Finset ℝ) (width : ℝ) : Prop :=
  ∀ start, ∃ t, start ≤ t ∧ t ≤ start + width ∧ LonelyAt readings t

/-- From a blocked instant, the next opening is at most one blocked
interval away and starts a full clear interval. -/
private theorem opening_window {a x : ℝ} (ha : 0 < a) (blocked : InWay a x) :
    x ≤ nextOpening a x ∧ nextOpening a x ≤ x + 1 / (4 * a) ∧
      ∀ t, nextOpening a x ≤ t → t ≤ nextOpening a x + 3 / (4 * a) →
        (1 / 8 : ℝ) ≤ distInt (a * t) := by
  obtain ⟨k, hk⟩ := Fresh.Cascade.exists_near_int blocked
  have he := Fresh.Cascade.nextOpening_eq hk
  have hphase : a * nextOpening a x = (k : ℝ) + 1 / 8 := by
    rw [he, mul_div_cancel₀ _ ha.ne']
  have hstep : a * (1 / (4 * a)) = 1 / 4 := by field_simp
  have hclear : a * (3 / (4 * a)) = 3 / 4 := by field_simp
  refine ⟨(Fresh.Cascade.lt_nextOpening ha blocked).le, ?_, ?_⟩
  · have hlo := (abs_lt.mp hk).1
    apply le_of_mul_le_mul_left _ ha
    rw [mul_add, hstep, hphase]
    linarith
  · intro t ht hu
    apply Fresh.Localisation.clear_of_window k
    · simpa only [hphase] using mul_le_mul_of_nonneg_left ht ha.le
    · have h := mul_le_mul_of_nonneg_left hu ha.le
      rw [mul_add, hclear, hphase] at h
      linarith

/-- One reading is clear somewhere within a single blocking-zone width. -/
theorem single_gap {a : ℝ} (ha : 0 < a) : ClearGap {a} (1 / (4 * a)) := by
  intro x
  by_cases blocked : InWay a x
  · obtain ⟨hl,hu,hc⟩ := opening_window ha blocked
    exact ⟨nextOpening a x, hl, hu, fun f hf => by
      rw [Finset.mem_singleton] at hf
      subst f
      exact hc _ le_rfl (le_add_of_nonneg_right (by positivity))⟩
  · refine ⟨x, le_rfl, le_add_of_nonneg_right (by positivity), fun f hf => ?_⟩
    rw [Finset.mem_singleton] at hf
    subst f
    exact not_inWay_iff.mp blocked

/-- At most two short advances and one slow advance are needed. If the
short advances do not fit, the faster reading stays clear during the slow one. -/
theorem pair_gap_half {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ClearGap {a, b} (1 / (2 * a)) := by
  intro x
  have hb := ha.trans_le hab
  have hshort : 1 / (4 * b) ≤ 1 / (4 * a) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hhalf : 1 / (2 * a) = 2 * (1 / (4 * a)) := by ring
  have hlong : 3 / (4 * a) = 3 * (1 / (4 * a)) := by ring
  have select (t : ℝ) (ht : x ≤ t) (hu : t ≤ x + 1 / (2 * a))
      (ca : (1 / 8 : ℝ) ≤ distInt (a * t)) (cb : (1 / 8 : ℝ) ≤ distInt (b * t)) :
      ∃ t : ℝ, x ≤ t ∧ t ≤ x + 1 / (2 * a) ∧
        ∀ f ∈ ({a, b} : Finset ℝ), (1 / 8 : ℝ) ≤ distInt (f * t) := by
    refine ⟨t, ht, hu, fun f hf => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ca
    · exact cb
  by_cases ax : InWay a x
  · obtain ⟨he, hu, hc⟩ := opening_window ha ax
    obtain ⟨t, ht, ht', cb⟩ := single_gap hb (nextOpening a x)
    exact select t (he.trans ht) (by linarith) (hc t ht (by linarith))
      (cb b (Finset.mem_singleton_self b))
  by_cases bx : InWay b x
  · let y := nextOpening b x
    obtain ⟨hy, hy', cy⟩ := opening_window hb bx
    change x ≤ y at hy
    change y ≤ x + 1 / (4 * b) at hy'
    by_cases ay : InWay a y
    · let z := nextOpening a y
      obtain ⟨hz, hz', cz⟩ := opening_window ha ay
      change y ≤ z at hz
      change z ≤ y + 1 / (4 * a) at hz'
      by_cases ratio : b ≤ 2 * a
      · have hh : 1 / (4 * a) ≤ 3 / (4 * b) := by
          rw [le_div_iff₀ (by positivity : 0 < 4 * b)]
          have hm := mul_le_mul_of_nonneg_left ratio
            (by positivity : 0 ≤ 1 / (4 * a))
          have heq : 1 / (4 * a) * (4 * (2 * a)) = 2 := by field_simp
          nlinarith only [hm, heq]
        exact select z (hy.trans hz) (by linarith) (cz z le_rfl (le_add_of_nonneg_right (by positivity : 0 ≤ 3 / (4 * a))))
          (cy z hz (by linarith))
      · have hh : 2 * (1 / (4 * b)) ≤ 1 / (4 * a) := by
          rw [show 2 * (1 / (4 * b)) = 1 / (2 * b) by ring]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        obtain ⟨t, ht, ht', cb⟩ := single_gap hb z
        exact select t (hy.trans (hz.trans ht)) (by linarith) (cz t ht (by linarith))
          (cb b (Finset.mem_singleton_self b))
    · exact select y hy (by linarith) (le_of_not_gt ay) (cy y le_rfl (le_add_of_nonneg_right (by positivity : 0 ≤ 3 / (4 * b))))
  · exact select x le_rfl (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (2 * a))) (le_of_not_gt ax) (le_of_not_gt bx)

/-- Try the existing block first. If its witness is blocked by the new
reading, retry from that reading's next opening. -/
theorem insert_gap {F : Finset ℝ} {a D : ℝ} (ha : 0 < a)
    (short : D ≤ 3 / (4 * a)) (gap : ClearGap F D) :
    ClearGap (insert a F) (2 * D + 1 / (4 * a)) := by
  intro x
  obtain ⟨y, hxy, hy, cy⟩ := gap x
  have hD : 0 ≤ D := by linarith
  have hstep : 0 ≤ 1 / (4 * a) := by positivity
  by_cases blocked : InWay a y
  · obtain ⟨he, hu, hc⟩ := opening_window ha blocked
    obtain ⟨t, ht, ht', ct⟩ := gap (nextOpening a y)
    refine ⟨t, hxy.trans (he.trans ht), by linarith, fun f hf => ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact hc t ht (by linarith)
    · exact ct f hf
  · refine ⟨y, hxy, by linarith, fun f hf => ?_⟩
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact le_of_not_gt blocked
    · exact cy f hf

theorem triple_gap {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ClearGap {a, b, c} (1 / b + 1 / (4 * a)) := by
  have hb := ha.trans_le hab
  have hle : 1 / (2 * b) ≤ 1 / (2 * a) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hdiff : 3 / (4 * a) - 1 / (2 * a) = 1 / (4 * a) := by ring
  have hpos : 0 ≤ 1 / (4 * a) := by positivity
  have h := insert_gap ha (by linarith : 1 / (2 * b) ≤ 3 / (4 * a))
    (pair_gap_half hb hbc)
  simpa only [show 2 * (1 / (2 * b)) = 1 / b by ring] using h

#print axioms single_gap
#print axioms pair_gap_half
#print axioms insert_gap
#print axioms triple_gap

end Fresh.CascadeBlockGaps

namespace Fresh.CascadeBlockGaps

open Fresh.Cascade

/-- Compose the individual blocking widths in decreasing rate order.
This retains the benefit of a very fast last reading. -/
theorem triple_gap_weighted {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ClearGap {a, b, c} (1/(4*a) + 2/(4*b) + 4/(4*c)) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have ba : 1/(4*b) ≤ 1/(4*a) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have cb : 1/(4*c) ≤ 1/(4*b) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have bwidth : 0 < 1/(4*b) := by positivity
  have awidth : 0 < 1/(4*a) := by positivity
  have bclear : 1/(4*c) ≤ 3/(4*b) := by
    rw [show 3/(4*b) = 3*(1/(4*b)) by ring]
    linarith
  have pair := insert_gap hb bclear (single_gap hc)
  have aclear : 2*(1/(4*c)) + 1/(4*b) ≤ 3/(4*a) := by
    rw [show 3/(4*a) = 3*(1/(4*a)) by ring]
    linarith
  convert insert_gap ha aclear pair using 1 <;> ring

#print axioms triple_gap_weighted

end Fresh.CascadeBlockGaps
