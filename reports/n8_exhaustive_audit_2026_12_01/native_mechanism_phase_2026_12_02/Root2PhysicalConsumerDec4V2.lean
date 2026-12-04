import Root2NativeSeedRouteDec4V24
import Root1PhysicalTransportDec4V1

/-! Explicit physical consumer for the whole closed Parent2 theorem. The
normalized image equality is a local premise; this does not assert that every
physical arrangement supplies a Parent2 normalization. -/
namespace N8Review.Root2PhysicalConsumerDec4V2

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Root2NativeSeedRouteDec4V2 N8Review.Root2NativeSeedRouteDec4V24

/-- [PROVISIONAL: counting tool] Given explicit physical arrangement and
least-disparity data, plus the actual normalized-image equality and the full
closed Root2Domain hypothesis, reuse the checked Parent2 cascade and the paid
generic transport. The returned `s` records normalized and physical times. -/
theorem root2_physical_isolation_of_normalized {v : Fin 8 → ℝ}
    (hv : Fresh.IsArrangement v) {k : Fin 8} {m : ℝ}
    (hm : Fresh.IsDmin v k m) {g : Fin 7 → ℝ}
    (himage : Finset.image g Finset.univ =
      Finset.image (fun d : ℝ => d / m) (Fresh.disparitySet v k))
    (hp : Root2Domain g) :
    ∃ s : ℝ, (1/8:ℝ) ≤ s ∧
      Fresh.Cascade.LonelyAt (readings g) s ∧
      1/(8*m) ≤ s/m ∧
      Fresh.IsolatedAt v k (s/m) ∧
      Fresh.Isolation v k ∧
      Fresh.CascadeFixes (Fresh.disparitySet v k) (1/(8*m)) := by
  exact N8Review.Root1PhysicalTransportDec4V1.physical_of_normalized_cascadeFixes
    hv hm himage (root2_native_cascade_fixes hp)

#print axioms root2_physical_isolation_of_normalized
end N8Review.Root2PhysicalConsumerDec4V2
