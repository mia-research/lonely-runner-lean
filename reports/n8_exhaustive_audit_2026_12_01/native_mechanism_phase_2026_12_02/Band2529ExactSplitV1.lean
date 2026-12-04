import Mathlib

/-! Report-only correction of the saved splitter's node partition.
No statement about retrospective coverage of the saved population. -/
namespace N8Review.Band2529ExactSplit

noncomputable def InNode {ι : Type*} (K W : ι → ℝ) (D : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, K i ≤ D * x i ∧ D * x i ≤ K i + W i

noncomputable def childK {ι : Type*} (K W : ι → ℝ)
    (mask bits : ι → Bool) (i : ι) : ℝ :=
  2 * K i + if mask i && bits i then W i else 0

noncomputable def childW {ι : Type*} (W : ι → ℝ) (mask : ι → Bool) (i : ι) : ℝ :=
  if mask i then W i else 2 * W i

theorem child_subset_parent {ι : Type*} (K W : ι → ℝ) (D : ℝ)
    (mask bits : ι → Bool) (x : ι → ℝ)
    (hx : InNode (childK K W mask bits) (childW W mask) (2*D) x) :
    InNode K W D x := by
  intro i
  have hi := hx i
  cases hm : mask i <;> cases hb : bits i <;>
    simp only [childK, childW, hm, hb, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, if_false, if_true,
      add_zero] at hi <;> constructor <;> nlinarith [hi.1, hi.2]

theorem parent_has_child {ι : Type*} (K W : ι → ℝ) (D : ℝ)
    (mask : ι → Bool) (x : ι → ℝ) (hx : InNode K W D x) :
    ∃ bits : ι → Bool, InNode (childK K W mask bits) (childW W mask) (2*D) x := by
  classical
  let bits : ι → Bool := fun i => decide (K i + W i / 2 < D*x i)
  refine ⟨bits, ?_⟩
  intro i
  have hi := hx i
  by_cases hm : mask i = true
  · by_cases ht : K i + W i / 2 < D*x i
    · simp only [childK, childW, hm, bits, ht, decide_true, Bool.true_and,
        if_true]
      constructor <;> nlinarith [hi.1, hi.2]
    · simp only [childK, childW, hm, bits, ht, decide_false, Bool.true_and,
        Bool.false_eq_true, if_false, if_true, add_zero]
      constructor <;> nlinarith [hi.1, hi.2]
  · have hf : mask i = false := Bool.eq_false_iff.mpr hm
    simp only [childK, childW, hf, Bool.false_and, Bool.false_eq_true,
      if_false, add_zero]
    constructor <;> nlinarith [hi.1, hi.2]

theorem exact_partition {ι : Type*} (K W : ι → ℝ) (D : ℝ)
    (mask : ι → Bool) (x : ι → ℝ) :
    InNode K W D x ↔
      ∃ bits : ι → Bool, InNode (childK K W mask bits) (childW W mask) (2*D) x := by
  constructor
  · exact parent_has_child K W D mask x
  · rintro ⟨bits, hx⟩
    exact child_subset_parent K W D mask bits x hx

theorem node_division_form {ι : Type*} (K W : ι → ℝ) (D : ℝ)
    (hD : 0 < D) (x : ι → ℝ) :
    InNode K W D x ↔ ∀ i, K i / D ≤ x i ∧ x i ≤ (K i + W i) / D := by
  simp only [InNode, div_le_iff₀ hD, le_div_iff₀ hD, mul_comm]

/-- The old low/high selected-coordinate union stops at K+1, independent of W. -/
theorem old_selected_union (K D x : ℝ) :
    ((2*K ≤ (2*D)*x ∧ (2*D)*x ≤ 2*K+1) ∨
      (2*K+1 ≤ (2*D)*x ∧ (2*D)*x ≤ 2*K+2)) ↔
    (K ≤ D*x ∧ D*x ≤ K+1) := by
  constructor
  · rintro (h | h) <;> constructor <;> nlinarith [h.1,h.2]
  · rintro ⟨hl,hu⟩
    by_cases h : (2*D)*x ≤ 2*K+1
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith

theorem reset_omitted_slab (K W D x : ℝ)
    (hl : K+1 < D*x) (hu : D*x ≤ K+W) :
    (K ≤ D*x ∧ D*x ≤ K+W) ∧
    ¬ ((2*K ≤ (2*D)*x ∧ (2*D)*x ≤ 2*K+1) ∨
      (2*K+1 ≤ (2*D)*x ∧ (2*D)*x ≤ 2*K+2)) := by
  refine ⟨⟨by linarith, hu⟩, ?_⟩
  rw [old_selected_union]
  intro h
  linarith [h.2]

#print axioms child_subset_parent
#print axioms parent_has_child
#print axioms exact_partition
#print axioms node_division_form
#print axioms old_selected_union
#print axioms reset_omitted_slab
end N8Review.Band2529ExactSplit
