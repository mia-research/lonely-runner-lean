import Root1PhysicalTransportDec4V1
import Root1NativeAnchorsDec4V5

/-!
Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-04, task RW3-ROOT1-PHYSICAL). NOT compiled
here; root owns the compiler.

IMPORT PLACEHOLDER (root-readable). `Root1NativeAnchorsDec4V5` is the STAGED
candidate anchor, not an accepted module (V2 failed; none accepted at the time
of writing). This file is held, not submitted, until root names the final
anchor version. If root names a version other than V5, this file is not edited;
a new consumer version is written whose only changes are the import line and
the one qualified name below.

Consumer: on the closed normalized `Root1Domain`, the anchor's
`root1_closed_domain_cascade_fixes` discharges the local normalized premise of
`Root1PhysicalTransportDec4V1.physical_of_normalized_cascadeFixes`.
Physical speeds stay positive and distinct (`hv`); the subject is `k` with
`d_min = m`; the image identification `himage` is a hypothesis. This file does
NOT assert that every physical arrangement or subject has a `g` with
`Root1Domain g` and `himage`; that membership is the unresolved complement.
-/

namespace N8Review.Root1PhysicalConsumerDec4V1

open Fresh Fresh.Cascade
open N8Review.Root1EndpointSlowTransfer

theorem root1_physical_isolation_and_cascadeFixes {v : Fin 8 → ℝ}
    (hv : Fresh.IsArrangement v) {k : Fin 8} {m : ℝ} (hm : Fresh.IsDmin v k m)
    {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (himage : Finset.image g Finset.univ =
      Finset.image (fun d : ℝ => d / m) (Fresh.disparitySet v k)) :
    ∃ s : ℝ, (1/8:ℝ) ≤ s ∧
      Fresh.Cascade.LonelyAt (N8Review.Parent2529CascadeV3.readings g) s ∧
      1 / (8 * m) ≤ s / m ∧
      Fresh.IsolatedAt v k (s / m) ∧
      Fresh.Isolation v k ∧
      Fresh.CascadeFixes (Fresh.disparitySet v k) (1 / (8 * m)) :=
  N8Review.Root1PhysicalTransportDec4V1.physical_of_normalized_cascadeFixes
    hv hm himage
    (N8Review.Root1NativeAnchorsDec4V5.root1_closed_domain_cascade_fixes hp)

#print axioms root1_physical_isolation_and_cascadeFixes

end N8Review.Root1PhysicalConsumerDec4V1
