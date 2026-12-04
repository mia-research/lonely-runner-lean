import IntegratedNativeResultsV45

/-! Rules: 1, 6, 7, 8, 9, 13, 15, 16, 18, 22.
[P] PARTIAL: staged source, uncompiled by this worker; not accepted.
Target 2 of ZCodeTailCanonicalHandoversDec4V4 with all six paid inequalities
carried into the canonical conclusion. Every other clause is retained.
All three moves are derived through the paid ACTIVE-reader maximum-opening
criterion in second_window_forced_three_handovers, with NoSecondClear supplied
by saved_noBand_supplies_second_clear_exclusion. No IsMove premise is supplied.
The displacement step is the actual cascade step: cascadeSeq_isMove is proved
from isMove_step for step. isMove_unique identifies each paid endpoint with
that step, preserving witnesses and ties. The inequalities are carried from
the paid conclusion; no handover algebra, cap or window-floor argument is added.
The seven numerical guards are retained from V4; the proof does not use them.
The entry T n = 9/8 is conditional. Old-reader clearance there is not assumed.
Normalized 1 is the smallest disparity reading. Physical speeds are positive
and pairwise distinct; normalized readings may tie. Physical per-subject use
still needs arrangement, subject, positive d_min, normalized-image equality
and time rescaling. This module does not supply that join, universal entry
reachability, later continuation or eventual isolation. No fewer-runner,
stationary-runner or literature result supplies a proof step here.
-/
namespace N8Review.ZCodeTailAnchorWindowDec4V1
open Fresh Fresh.Cascade
open N8Review.ComparableTailFirstMoves
open N8Review.ZCodeTailKAnchorAfterDec4V3

/-- Conditional canonical anchor prefix. Each of the three actual moves is
derived through the paid ACTIVE-reader maximum criterion, not supplied as an
IsMove premise. All six strict inequalities are the paid producer's conclusions. -/
theorem canonical_anchor_three_handovers (g : Fin 7 → ℝ)
    (pin : g 0 = 1) (ordered : Monotone g) (noBand : ¬SavedBandClearPoint g)
    (_aboveBand : 51 < g 6) (_sixthLarge : 17 < g 5)
    (_threeComparable : g 4 < (25/3 : ℝ) * g 3)
    (_twoComparable : g 5 < 6 * g 4) (_lastComparable : g 6 < 7 * g 5)
    (_topComparable : g 6 < 27 * g 4) (_fourthComparable : g 6 < 75 * g 3)
    (n : ℕ) (entry : cascadeSeq (Finset.univ.image g) (1/8) n = (9 : ℝ)/8) :
    let ds := Finset.univ.image g
    let T := cascadeSeq ds (1/8)
    ∃ v1 ∈ ds, ∃ v2 ∈ ds, ∃ v3 ∈ ds,
      v1 ≠ 1 ∧ v2 ≠ 1 ∧ v3 ≠ 1 ∧ v1 ≠ v2 ∧ v3 ≠ v2 ∧
      InWay v1 (T n) ∧ InWay v2 (T (n+1)) ∧ InWay v3 (T (n+2)) ∧
      T (n+1) = nextOpening v1 (T n) ∧
      T (n+2) = nextOpening v2 (T (n+1)) ∧
      T (n+3) = nextOpening v3 (T (n+2)) ∧
      IsMove ds (T n) (T (n+1)) ∧ IsMove ds (T (n+1)) (T (n+2)) ∧
      IsMove ds (T (n+2)) (T (n+3)) ∧
      (9 : ℝ) / 8 < T (n+1) ∧ T (n+1) < (11 : ℝ) / 8 ∧
      T (n+1) < T (n+2) ∧ T (n+2) < (13 : ℝ) / 8 ∧
      T (n+2) < T (n+3) ∧ T (n+3) < (15 : ℝ) / 8 ∧
      ¬InWay (1 : ℝ) (T (n+1)) ∧ ¬InWay (1 : ℝ) (T (n+2)) ∧
      ¬InWay (1 : ℝ) (T (n+3)) ∧
      (InWay v2 (T n) → 3*v1 < v2 ∧ ¬InWay v1 (T (n+2)) ∧ v3 ≠ v1) ∧
      ((v3 ≠ v1 ∧ v3 ≠ v2) ∨
       (v3 = v1 ∧ 3*v2 < v1 ∧ ¬InWay v2 (T n) ∧
        ∃ K : ℤ, (K : ℝ)+19/24 < v2*(T n) ∧ v2*(T n) ≤ (K : ℝ)+7/8 ∧
          |v2*(T (n+1))-((K : ℝ)+1)| < 1/8)) := by
  dsimp only
  have hmin : ∀ u ∈ Finset.univ.image g, (1 : ℝ) ≤ u := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    simpa only [pin] using ordered (Fin.zero_le i)
  have hno2 := saved_noBand_supplies_second_clear_exclusion g noBand
  obtain ⟨v1, hv1, v2, hv2, v3, hv3, hn1, hn2, hn3, hn12, hn32,
    hw1, hw2, hw3, hm1, hm2, hm3, hlo1, hhi1, hlo2, hhi2, hlo3, hhi3,
    hcl1, hcl2, hcl3, hreturned, hsplit⟩ :=
    second_window_forced_three_handovers hno2 hmin
  have h1 : cascadeSeq (Finset.univ.image g) (1/8) (n+1) =
      nextOpening v1 ((9 : ℝ)/8) := by
    apply isMove_unique (t := (9 : ℝ)/8) _ hm1
    simpa only [entry] using cascadeSeq_isMove (Finset.univ.image g) (1/8) n
  have h2 : cascadeSeq (Finset.univ.image g) (1/8) (n+2) =
      nextOpening v2 (nextOpening v1 ((9 : ℝ)/8)) := by
    apply isMove_unique (t := nextOpening v1 ((9 : ℝ)/8)) _ hm2
    simpa only [h1] using cascadeSeq_isMove (Finset.univ.image g) (1/8) (n+1)
  have h3 : cascadeSeq (Finset.univ.image g) (1/8) (n+3) =
      nextOpening v3 (nextOpening v2 (nextOpening v1 ((9 : ℝ)/8))) := by
    apply isMove_unique (t := nextOpening v2 (nextOpening v1 ((9 : ℝ)/8))) _ hm3
    simpa only [h2] using cascadeSeq_isMove (Finset.univ.image g) (1/8) (n+2)
  refine ⟨v1, hv1, v2, hv2, v3, hv3, ?_⟩
  rw [entry, h1, h2, h3]
  exact ⟨hn1, hn2, hn3, hn12, hn32, hw1, hw2, hw3, rfl, rfl, rfl,
    hm1, hm2, hm3, hlo1, hhi1, hlo2, hhi2, hlo3, hhi3,
    hcl1, hcl2, hcl3, hreturned, hsplit⟩
#print axioms canonical_anchor_three_handovers


end N8Review.ZCodeTailAnchorWindowDec4V1
