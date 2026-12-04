import IntegratedNativeResultsV44

/-! Rules: 1, 6, 7, 8, 9, 13, 15, 16, 18, 22.
Staged source, not compiled by this worker.
Canonical assembly of targets 1 and 2 of ZCodeComparableTailTarget2026_12_04_v1.
The seven numerical guards below are exactly the note's residual guards;
the paid producers need only pin/order/noBand, so those guards are unused.
Normalized 1 is the smallest disparity reading. Physical per-subject use
still requires arrangement, subject, positive d_min, normalized-image equality
and time rescaling; this module does not perform that join.
-/
namespace N8Review.ZCodeTailCanonicalHandoversDec4V1
open Fresh Fresh.Cascade
open N8Review.ComparableTailFirstMoves
open N8Review.TailThirdHandover
open N8Review.ZCodeTailKAnchorAfterDec4V3

/-- Internal determinism helper: each of its three moves is an explicit
IsMove premise, kept as supplied. Canonical edges are the framework's actual
steps (cascadeSeq_isMove, proved from isMove_step), not opening identities. -/
private theorem canonical_three_edges (ds : Finset ℝ) (t0 : ℝ) (n : ℕ)
    {A B C D : ℝ} (hA : cascadeSeq ds t0 n = A)
    (hm1 : IsMove ds A B) (hm2 : IsMove ds B C) (hm3 : IsMove ds C D) :
    cascadeSeq ds t0 (n+1) = B ∧ cascadeSeq ds t0 (n+2) = C ∧
      cascadeSeq ds t0 (n+3) = D := by
  have h1 : cascadeSeq ds t0 (n+1) = B := by
    apply isMove_unique (t := A) _ hm1
    simpa only [hA] using cascadeSeq_isMove ds t0 n
  have h2 : cascadeSeq ds t0 (n+2) = C := by
    apply isMove_unique (t := B) _ hm2
    simpa only [h1] using cascadeSeq_isMove ds t0 (n+1)
  have h3 : cascadeSeq ds t0 (n+3) = D := by
    apply isMove_unique (t := C) _ hm3
    simpa only [h2] using cascadeSeq_isMove ds t0 (n+2)
  exact ⟨h1, h2, h3⟩
#print axioms canonical_three_edges

/-- Target 1. Each of T0→T1, T1→T2, T2→T3 is derived through the paid
ACTIVE-reader maximum-opening criterion in normalized_tail_third_handover.
There is no supplied IsMove premise. Uniqueness identifies these moves with
the actual cascade steps, preserving the paid witnesses and ties. -/
theorem canonical_initial_three_handovers (g : Fin 7 → ℝ)
    (pin : g 0 = 1) (ordered : Monotone g) (noBand : ¬SavedBandClearPoint g)
    (_aboveBand : 51 < g 6) (_sixthLarge : 17 < g 5)
    (_threeComparable : g 4 < (25/3 : ℝ) * g 3)
    (_twoComparable : g 5 < 6 * g 4) (_lastComparable : g 6 < 7 * g 5)
    (_topComparable : g 6 < 27 * g 4) (_fourthComparable : g 6 < 75 * g 3) :
    let ds := Finset.univ.image g
    let T := cascadeSeq ds (1/8)
    ∃ b ∈ ds, ∃ c ∈ ds, ∃ e ∈ ds,
      b ≠ c ∧ InWay b (T 0) ∧ InWay c (T 1) ∧ InWay e (T 2) ∧
      T 1 = nextOpening b (T 0) ∧ T 2 = nextOpening c (T 1) ∧
      T 3 = nextOpening e (T 2) ∧
      IsMove ds (T 0) (T 1) ∧ IsMove ds (T 1) (T 2) ∧ IsMove ds (T 2) (T 3) ∧
      e ≠ c ∧
      (InWay c (T 0) → 3*b < c ∧ ¬InWay b (T 2) ∧ e ≠ b) ∧
      ((e ≠ b ∧ e ≠ c) ∨
       (e = b ∧ 3*c < b ∧ ¬InWay c (T 0) ∧
        ∃ K : ℤ, (K : ℝ)+19/24 < c*(T 0) ∧ c*(T 0) ≤ (K : ℝ)+7/8 ∧
          |c*(T 1)-((K : ℝ)+1)| < 1/8)) := by
  dsimp only
  obtain ⟨b, hb, c, hc, e, he, hbc, hwb, hwc, hwe, hm1, hm2, hm3,
    hec, hreturned, hsplit⟩ := normalized_tail_third_handover g pin ordered noBand
  have h0 := cascadeSeq_zero (Finset.univ.image g) (1/8 : ℝ)
  obtain ⟨h1, h2, h3⟩ := canonical_three_edges (Finset.univ.image g) (1/8) 0
    h0 hm1 hm2 hm3
  refine ⟨b, hb, c, hc, e, he, ?_⟩
  simpa only [h0, h1, h2, h3] using
    (show b ≠ c ∧ InWay b (1/8) ∧ InWay c (nextOpening b (1/8)) ∧
      InWay e (nextOpening c (nextOpening b (1/8))) ∧
      nextOpening b (1/8) = nextOpening b (1/8) ∧
      nextOpening c (nextOpening b (1/8)) = nextOpening c (nextOpening b (1/8)) ∧
      nextOpening e (nextOpening c (nextOpening b (1/8))) =
        nextOpening e (nextOpening c (nextOpening b (1/8))) ∧
      _ from ⟨hbc, hwb, hwc, hwe, rfl, rfl, rfl, hm1, hm2, hm3,
        hec, hreturned, hsplit⟩)
#print axioms canonical_initial_three_handovers

/-- Target 2. Each of Tn→T(n+1), T(n+1)→T(n+2), T(n+2)→T(n+3) is
derived through the paid ACTIVE-reader maximum criterion in
second_window_forced_three_handovers, using the paid noBand exclusion.
No IsMove premise or clearance of old readers at Tn is supplied. The entry
Tn=9/8 is conditional and does not assert universal reachability. -/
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
    hw1, hw2, hw3, hm1, hm2, hm3, _, _, _, _, _, _,
    hcl1, hcl2, hcl3, hreturned, hsplit⟩ :=
    second_window_forced_three_handovers hno2 hmin
  obtain ⟨h1, h2, h3⟩ := canonical_three_edges (Finset.univ.image g) (1/8) n
    entry hm1 hm2 hm3
  refine ⟨v1, hv1, v2, hv2, v3, hv3, ?_⟩
  simpa only [entry, h1, h2, h3] using
    (show v1 ≠ (1 : ℝ) ∧ v2 ≠ (1 : ℝ) ∧ v3 ≠ (1 : ℝ) ∧ v1 ≠ v2 ∧ v3 ≠ v2 ∧
      InWay v1 ((9 : ℝ)/8) ∧ InWay v2 (nextOpening v1 ((9 : ℝ)/8)) ∧
      InWay v3 (nextOpening v2 (nextOpening v1 ((9 : ℝ)/8))) ∧
      nextOpening v1 ((9 : ℝ)/8) = nextOpening v1 ((9 : ℝ)/8) ∧
      nextOpening v2 (nextOpening v1 ((9 : ℝ)/8)) =
        nextOpening v2 (nextOpening v1 ((9 : ℝ)/8)) ∧
      nextOpening v3 (nextOpening v2 (nextOpening v1 ((9 : ℝ)/8))) =
        nextOpening v3 (nextOpening v2 (nextOpening v1 ((9 : ℝ)/8))) ∧
      _ from ⟨hn1, hn2, hn3, hn12, hn32, hw1, hw2, hw3, rfl, rfl, rfl,
        hm1, hm2, hm3, hcl1, hcl2, hcl3, hreturned, hsplit⟩)
#print axioms canonical_anchor_three_handovers

end N8Review.ZCodeTailCanonicalHandoversDec4V1
