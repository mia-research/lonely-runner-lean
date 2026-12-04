import Parent2529CascadeV3
import Root1EndpointSlowTransferV4
import ClaudeRoot1Dec3ResidualStepV1

/-! [PROVISIONAL: covering] Exact consumer join for parent 1's six already
saved open residual cells. Cell definitions encode the denominator-16 open
faces and strict sorted interior. No generation or cascade execution occurs. -/
namespace N8Review.Root1ResidualJoinDec3V3
open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1Dec3ResidualStep

/-- The common strict interior of parent id 1's six denominator-16 cells. -/
def Parent1OpenBox (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  2 < g 1 ∧ g 1 < 3 ∧ 2 < g 2 ∧ g 2 < 3 ∧
  4 < g 3 ∧ g 3 < 5 ∧ 5 < g 4 ∧ g 4 < 6 ∧
  7 < g 5 ∧ g 5 < 8 ∧ 25 < g 6 ∧ g 6 < 26

def StrictParent1Order (g : Fin 7 → ℝ) : Prop :=
  g 1 < g 2 ∧ g 2 < g 3 ∧ g 3 < g 4 ∧ g 4 < g 5 ∧ g 5 < g 6

/-- Saved residual ordinal 0: source row [1,0,0,0,2,0,0,4,4,16,16,16,16]. -/
def Root1Cell0 (g : Fin 7 → ℝ) : Prop :=
  (Parent1OpenBox g ∧ StrictParent1Order g) ∧
  g 1 < 9/4 ∧ g 2 < 9/4 ∧ 41/8 < g 4

/-- Saved residual ordinal 1: source row [1,0,4,0,0,0,0,4,16,16,2,16,16]. -/
def Root1Cell1 (g : Fin 7 → ℝ) : Prop :=
  (Parent1OpenBox g ∧ StrictParent1Order g) ∧
  g 1 < 9/4 ∧ 9/4 < g 2 ∧ g 4 < 41/8

/-- Saved residual ordinal 2: source row [1,0,4,0,2,0,0,4,16,16,16,16,16]. -/
def Root1Cell2 (g : Fin 7 → ℝ) : Prop :=
  (Parent1OpenBox g ∧ StrictParent1Order g) ∧
  g 1 < 9/4 ∧ 9/4 < g 2 ∧ 41/8 < g 4

/-- Saved residual ordinal 3: source row [1,4,4,0,2,0,0,12,16,16,16,16,16]. -/
def Root1Cell3 (g : Fin 7 → ℝ) : Prop :=
  (Parent1OpenBox g ∧ StrictParent1Order g) ∧
  9/4 < g 1 ∧ g 1 < 11/4 ∧ 9/4 < g 2 ∧ 41/8 < g 4

/-- Saved residual ordinal 4: source row [1,12,4,0,0,0,0,16,16,16,2,16,16]. -/
def Root1Cell4 (g : Fin 7 → ℝ) : Prop :=
  (Parent1OpenBox g ∧ StrictParent1Order g) ∧
  11/4 < g 1 ∧ 9/4 < g 2 ∧ g 4 < 41/8

/-- Saved residual ordinal 5: source row [1,12,4,0,2,0,0,16,16,16,16,16,16]. -/
def Root1Cell5 (g : Fin 7 → ℝ) : Prop :=
  (Parent1OpenBox g ∧ StrictParent1Order g) ∧
  11/4 < g 1 ∧ 9/4 < g 2 ∧ 41/8 < g 4

def Root1SavedCell (g : Fin 7 → ℝ) : Prop :=
  Root1Cell0 g ∨ Root1Cell1 g ∨ Root1Cell2 g ∨
  Root1Cell3 g ∨ Root1Cell4 g ∨ Root1Cell5 g

/-- [PROVISIONAL: covering] Each exact saved open sorted cell is in the
continuous Root1Domain; the strict order is stronger than its weak order faces. -/
theorem root1_domain_of_parent1_open_box {g : Fin 7 → ℝ}
    (hb : Parent1OpenBox g) (hs : StrictParent1Order g) : Root1Domain g := by
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  rcases hs with ⟨h12,h23,_,_,_⟩
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- [PROVISIONAL: covering] Whole-cell domain join for all six saved records. -/
theorem root1_domain_of_saved_cell {g : Fin 7 → ℝ}
    (hc : Root1SavedCell g) : Root1Domain g := by
  rcases hc with hc | hc | hc | hc | hc | hc
  · exact root1_domain_of_parent1_open_box hc.1.1 hc.1.2
  · exact root1_domain_of_parent1_open_box hc.1.1 hc.1.2
  · exact root1_domain_of_parent1_open_box hc.1.1 hc.1.2
  · exact root1_domain_of_parent1_open_box hc.1.1 hc.1.2
  · exact root1_domain_of_parent1_open_box hc.1.1 hc.1.2
  · exact root1_domain_of_parent1_open_box hc.1.1 hc.1.2

/-- The accepted conditional Root1 family theorem consumes every saved cell
point satisfying the exact implication `ReachesX → XClear`. -/
theorem saved_cell_main_consumer {g : Fin 7 → ℝ}
    (hc : Root1SavedCell g) (hX : ReachesX g → XClear g) :
    CascadeFixes (readings g) (1/8) :=
  root1_cascade_fixes (root1_domain_of_saved_cell hc) hX

/-- The accepted older guarded family consumes each saved-cell point on its
closed old-guard face. -/
theorem saved_cell_old_guard_consumer {g : Fin 7 → ℝ}
    (hc : Root1SavedCell g) (hA : 9*g 3 ≤ 7*g 4)
    (hG : 41*g 3 ≤ 7*g 6) : CascadeFixes (readings g) (1/8) :=
  root1_guarded_cascade_fixes (root1_domain_of_saved_cell hc) hA hG

/-- [PROVISIONAL: covering] The exact BoxXY open box is contained in saved
residual ordinal 3, with strict ordering and open endpoints retained. -/
theorem boxXY_inside_saved_cell3 {g : Fin 7 → ℝ}
    (hb : BoxXY g) : Root1Cell3 g := by
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  have hout : Parent1OpenBox g := by
    refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hsort : StrictParent1Order g := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨⟨hout,hsort⟩, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Exact saved-cell join to the existing actual BoxXY cascade result. -/
theorem boxXY_saved_cell_cascade {g : Fin 7 → ℝ}
    (hb : BoxXY g) : Root1Cell3 g ∧ CascadeFixes (readings g) (1/8) :=
  ⟨boxXY_inside_saved_cell3 hb, boxXY_cascade_fixes hb⟩

/-- [PROVISIONAL: covering] The old guarded `Root1ResidualSlice` open box is
contained in saved residual ordinal 2; its accepted cascade theorem applies. -/
theorem old_slice_inside_saved_cell2 {g : Fin 7 → ℝ}
    (hs : Root1ResidualSlice g) : Root1Cell2 g := by
  rcases hs with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  have hout : Parent1OpenBox g := by
    refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hsort : StrictParent1Order g := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨⟨hout,hsort⟩, ?_, ?_, ?_⟩ <;> linarith

/- [PROVISIONAL: counting tool] The reused old Root1 residual-slice consumer
   reaches this via its existing clear-point bridge; preserve that tag. -/
theorem old_slice_saved_cell_cascade {g : Fin 7 → ℝ}
    (hs : Root1ResidualSlice g) :
    Root1Cell2 g ∧ CascadeFixes (readings g) (1/8) :=
  ⟨old_slice_inside_saved_cell2 hs, root1_residual_slice_cascade_fixes hs⟩

#print axioms root1_domain_of_parent1_open_box
#print axioms root1_domain_of_saved_cell
#print axioms saved_cell_main_consumer
#print axioms saved_cell_old_guard_consumer
#print axioms boxXY_inside_saved_cell3
#print axioms boxXY_saved_cell_cascade
#print axioms old_slice_inside_saved_cell2
#print axioms old_slice_saved_cell_cascade
end N8Review.Root1ResidualJoinDec3V3
