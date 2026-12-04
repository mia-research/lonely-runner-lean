import Band2529ExactSplitV1

namespace N8Review.Band2529SplitDomain
open N8Review.Band2529ExactSplit

/-- Restricting to the actual admissibility predicate preserves the exact split.
In particular P may impose the original sorted-reading inequalities. -/
theorem constrained_partition {ι : Type*} (K W : ι → ℝ) (D : ℝ)
    (mask : ι → Bool) (P : (ι → ℝ) → Prop) (x : ι → ℝ) :
    (P x ∧ InNode K W D x) ↔ ∃ bits : ι → Bool,
      P x ∧ InNode (childK K W mask bits) (childW W mask) (2*D) x := by
  constructor
  · rintro ⟨hp,hx⟩
    obtain ⟨bits,hb⟩ := parent_has_child K W D mask x hx
    exact ⟨bits,hp,hb⟩
  · rintro ⟨bits,hp,hb⟩
    exact ⟨hp,child_subset_parent K W D mask bits x hb⟩

/-- Domain-wide child conclusions assemble, provided EVERY independent child
is discharged. This is not a theorem that stored legacy children do so. -/
theorem assemble_children {ι : Type*} (K W : ι → ℝ) (D : ℝ)
    (mask : ι → Bool) (P Q : (ι → ℝ) → Prop)
    (hchildren : ∀ bits x, P x →
      InNode (childK K W mask bits) (childW W mask) (2*D) x → Q x) :
    ∀ x, P x → InNode K W D x → Q x := by
  intro x hp hx
  obtain ⟨bits,hb⟩ := parent_has_child K W D mask x hx
  exact hchildren bits x hp hb

/-- Even with correct half-widths, emitting only all-low/all-high children
omits every mixed strict interior in two selected coordinates. -/
theorem diagonal_mixed_omitted (Ki Wi Kj Wj D xi xj : ℝ)
    (hil : Ki < D*xi) (hiu : D*xi < Ki+Wi/2)
    (hjl : Kj+Wj/2 < D*xj) (hju : D*xj < Kj+Wj) :
    (Ki ≤ D*xi ∧ D*xi ≤ Ki+Wi) ∧
    (Kj ≤ D*xj ∧ D*xj ≤ Kj+Wj) ∧
    ¬ ((2*Ki ≤ (2*D)*xi ∧ (2*D)*xi ≤ 2*Ki+Wi ∧
        2*Kj ≤ (2*D)*xj ∧ (2*D)*xj ≤ 2*Kj+Wj) ∨
       (2*Ki+Wi ≤ (2*D)*xi ∧ (2*D)*xi ≤ 2*Ki+2*Wi ∧
        2*Kj+Wj ≤ (2*D)*xj ∧ (2*D)*xj ≤ 2*Kj+2*Wj)) := by
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  rintro (h | h)
  · nlinarith [h.2.2.2]
  · nlinarith [h.1]

#print axioms constrained_partition
#print axioms assemble_children
#print axioms diagonal_mixed_omitted
end N8Review.Band2529SplitDomain
