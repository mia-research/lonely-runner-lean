import Root2PhysicalConsumerDec4V2

/-! [PROVISIONAL: covering] Exact consumer join for the seven saved open
residual cells at zero-based parent ordinal 2. Bounds encode the denominator-
16 row faces and preserve the strict sorted interior. -/
namespace N8Review.Root2ResidualJoinDec4V2

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Root2NativeSeedRouteDec4V2 N8Review.Root2NativeSeedRouteDec4V24
open N8Review.Root2PhysicalConsumerDec4V2

def Parent2OpenBox (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  2 < g 1 ∧ g 1 < 3 ∧ 2 < g 2 ∧ g 2 < 3 ∧
  4 < g 3 ∧ g 3 < 5 ∧ 6 < g 4 ∧ g 4 < 7 ∧
  7 < g 5 ∧ g 5 < 8 ∧ 25 < g 6 ∧ g 6 < 26

def StrictParent2Order (g : Fin 7 → ℝ) : Prop :=
  g 1 < g 2 ∧ g 2 < g 3 ∧ g 3 < g 4 ∧ g 4 < g 5 ∧ g 5 < g 6

/-- Saved residual ordinal 0: row [2,0,0,2,0,0,0,4,4,16,16,16,16]. -/
def Root2Cell0 (g : Fin 7 → ℝ) : Prop :=
  (Parent2OpenBox g ∧ StrictParent2Order g) ∧
  g 1 < 9/4 ∧ g 2 < 9/4 ∧ 33/8 < g 3

/-- Saved residual ordinal 1: row [2,0,4,0,0,0,0,4,16,2,16,16,16]. -/
def Root2Cell1 (g : Fin 7 → ℝ) : Prop :=
  (Parent2OpenBox g ∧ StrictParent2Order g) ∧
  g 1 < 9/4 ∧ 9/4 < g 2 ∧ g 3 < 33/8

/-- Saved residual ordinal 2: row [2,0,4,2,0,0,0,4,16,16,16,16,16]. -/
def Root2Cell2 (g : Fin 7 → ℝ) : Prop :=
  (Parent2OpenBox g ∧ StrictParent2Order g) ∧
  g 1 < 9/4 ∧ 9/4 < g 2 ∧ 33/8 < g 3

/-- Saved residual ordinal 3: row [2,4,4,2,0,0,0,8,16,16,16,16,16]. -/
def Root2Cell3 (g : Fin 7 → ℝ) : Prop :=
  (Parent2OpenBox g ∧ StrictParent2Order g) ∧
  9/4 < g 1 ∧ g 1 < 5/2 ∧ 9/4 < g 2 ∧ 33/8 < g 3

/-- Saved residual ordinal 4: row [2,8,4,2,0,0,0,12,16,16,16,16,16]. -/
def Root2Cell4 (g : Fin 7 → ℝ) : Prop :=
  (Parent2OpenBox g ∧ StrictParent2Order g) ∧
  5/2 < g 1 ∧ g 1 < 11/4 ∧ 9/4 < g 2 ∧ 33/8 < g 3

/-- Saved residual ordinal 5: row [2,12,4,0,0,0,0,16,16,2,16,16,16]. -/
def Root2Cell5 (g : Fin 7 → ℝ) : Prop :=
  (Parent2OpenBox g ∧ StrictParent2Order g) ∧
  11/4 < g 1 ∧ 9/4 < g 2 ∧ g 3 < 33/8

/-- Saved residual ordinal 6: row [2,12,4,2,0,0,0,16,16,16,16,16,16]. -/
def Root2Cell6 (g : Fin 7 → ℝ) : Prop :=
  (Parent2OpenBox g ∧ StrictParent2Order g) ∧
  11/4 < g 1 ∧ 9/4 < g 2 ∧ 33/8 < g 3

def Root2SavedCell (g : Fin 7 → ℝ) : Prop :=
  Root2Cell0 g ∨ Root2Cell1 g ∨ Root2Cell2 g ∨ Root2Cell3 g ∨
  Root2Cell4 g ∨ Root2Cell5 g ∨ Root2Cell6 g

/-- [PROVISIONAL: covering] The saved open box and strict sorting imply the
closed continuous Parent2Domain (only the weaker coordinate/order bounds are
needed). -/
theorem root2_domain_of_saved_open_box {g : Fin 7 → ℝ}
    (hb : Parent2OpenBox g) (hs : StrictParent2Order g) : Root2Domain g := by
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩
  rcases hs with ⟨h12,h23,_,_,_⟩
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- [PROVISIONAL: covering] Exact membership join for all seven existing
sorted residual cells of parent ordinal 2. -/
theorem root2_domain_of_saved_cell {g : Fin 7 → ℝ}
    (hc : Root2SavedCell g) : Root2Domain g := by
  rcases hc with hc | hc | hc | hc | hc | hc | hc
  · exact root2_domain_of_saved_open_box hc.1.1 hc.1.2
  · exact root2_domain_of_saved_open_box hc.1.1 hc.1.2
  · exact root2_domain_of_saved_open_box hc.1.1 hc.1.2
  · exact root2_domain_of_saved_open_box hc.1.1 hc.1.2
  · exact root2_domain_of_saved_open_box hc.1.1 hc.1.2
  · exact root2_domain_of_saved_open_box hc.1.1 hc.1.2
  · exact root2_domain_of_saved_open_box hc.1.1 hc.1.2

/-- Saved-cell consumer to the checked whole-parent normalized cascade. -/
theorem root2_saved_cell_cascade {g : Fin 7 → ℝ}
    (hc : Root2SavedCell g) : CascadeFixes (readings g) (1/8) :=
  root2_native_cascade_fixes (root2_domain_of_saved_cell hc)

/-- [PROVISIONAL: covering] Exact physical consumer for each of the seven
saved root-2 sorted cells. The arrangement, least subject, and normalized
image equality remain explicit premises. -/
theorem root2_saved_cell_physical {v : Fin 8 → ℝ}
    (hv : Fresh.IsArrangement v) {k : Fin 8} {m : ℝ}
    (hm : Fresh.IsDmin v k m) {g : Fin 7 → ℝ}
    (himage : Finset.image g Finset.univ =
      Finset.image (fun d : ℝ => d / m) (Fresh.disparitySet v k))
    (hc : Root2SavedCell g) :
    ∃ s : ℝ, (1/8:ℝ) ≤ s ∧
      Fresh.Cascade.LonelyAt (readings g) s ∧
      1/(8*m) ≤ s/m ∧
      Fresh.IsolatedAt v k (s/m) ∧
      Fresh.Isolation v k ∧
      Fresh.CascadeFixes (Fresh.disparitySet v k) (1/(8*m)) := by
  exact root2_physical_isolation_of_normalized hv hm himage
    (root2_domain_of_saved_cell hc)

#print axioms root2_domain_of_saved_open_box
#print axioms root2_domain_of_saved_cell
#print axioms root2_saved_cell_cascade
#print axioms root2_saved_cell_physical
end N8Review.Root2ResidualJoinDec4V2
