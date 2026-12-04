import TailKFreshReaderRollingDec3V3

set_option maxHeartbeats 800000

/-! Exact interaction of the two possible named fresh returners with the
actual maximum-selected move at K. This retains ties and does not assume an
outsider winner. -/
namespace N8Review.TailKFreshReaderRollingDec3V5
open Fresh Fresh.Cascade
open N8Review.TailThirdHandover

private theorem actual_max_opening {ds : Finset ℝ} {q r K : ℝ}
    (hm : IsMove ds K (nextOpening q K)) (hq : q∈ds) (hwq : InWay q K)
    (hr : r∈ds) (hwr : InWay r K) : nextOpening r K≤nextOpening q K := by
  rcases hm with hfix | ⟨d,hd,hwd,heq,hmax⟩
  · exact (hfix.1 q hq hwq).elim
  · exact hmax r hr hwr

/-- If both old readers are freshly active at K, the actual selected reader
is either c, f, or a different active reader. In every case the true maxima
comparisons are retained; selecting c makes f clear by c's opening, and
selecting f gives the exact clear-or-faster split for c. -/
theorem fresh_pair_actual_K_resolution {ds : Finset ℝ} {b c f x r K : ℝ}
    (hc : 0<c) (hf : 0<f) (hcmem : c∈ds) (hfmem : f∈ds)
    (hbclear : ¬InWay b K) (hxclear : ¬InWay x K) (h1clear : ¬InWay 1 K)
    (hratio : 7*f<3*c)
    (hwc : InWay c K) (hwf : InWay f K)
    (hr : r∈ds) (hwr : InWay r K)
    (hm : IsMove ds K (nextOpening r K)) :
    nextOpening c K≤nextOpening r K ∧ nextOpening f K≤nextOpening r K ∧
      (r=c → ¬InWay f (nextOpening c K)) ∧
      (r=f → (¬InWay c (nextOpening f K) ∨ 3*f<c)) ∧
      (r≠c ∧ r≠f → r≠b ∧ r≠x ∧ r≠1) := by
  have hcmpc := actual_max_opening hm hr hwr hcmem hwc
  have hcmpf := actual_max_opening hm hr hwr hfmem hwf
  have hcSelected : r=c → ¬InWay f (nextOpening c K) := by
    intro hrc hret
    subst r
    have hmove : IsMove ds K (nextOpening c K) := hm
    have hfast := returned_second_excludes_first hc hf hfmem hwc hwf hmove hret
    linarith [hfast.1,hratio]
  have hfSelected : r=f → (¬InWay c (nextOpening f K) ∨ 3*f<c) := by
    intro hrf
    subst r
    by_cases hclear : ¬InWay c (nextOpening f K)
    · exact Or.inl hclear
    · have hmove : IsMove ds K (nextOpening f K) := hm
      have hfast := returned_second_excludes_first hf hc hcmem hwf hwc hmove
        (Classical.not_not.mp hclear)
      exact Or.inr hfast.1
  have hother : r≠c ∧ r≠f → r≠b ∧ r≠x ∧ r≠1 := by
    intro hnot
    have hrb : r≠b := by intro heq; subst r; exact hbclear hwr
    have hrx : r≠x := by intro heq; subst r; exact hxclear hwr
    have hr1 : r≠1 := by intro heq; subst r; exact h1clear hwr
    exact ⟨hrb,hrx,hr1⟩
  exact ⟨hcmpc,hcmpf,hcSelected,hfSelected,hother⟩

#print axioms actual_max_opening
#print axioms fresh_pair_actual_K_resolution
end N8Review.TailKFreshReaderRollingDec3V5
