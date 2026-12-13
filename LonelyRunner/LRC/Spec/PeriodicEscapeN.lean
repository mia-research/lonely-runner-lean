import LonelyRunner.LRC.Spec.ArrangementGridN

/-!
# Periodic core plus one reading: escape along the period lifts, every order `n ≥ 4` (E1085)

A colleague note of 2026-12-13 ("Finite escape from phase locking") states a short-arc escape lemma.  Its phase-walk
core is `ArrangementGrid.step_clear` (E1077).  Here is its periodic-core form.

* `periodic_escape` — readings `core` with a common period `P` (`a P ∈ ℤ`), all clear at `t₀` at threshold `1/n`;
  a reading `q` with `qP ∉ ℤ`.  Then for some `m ≤ max 1 ⌈2/(n · circDist (qP))⌉` every reading of `core` and `q`
  are clear at `t₀ + mP`.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option linter.style.longLine false

namespace LRC.SpecN.PeriodicEscape

open LRC.SpecN.ArrangementGrid

theorem periodic_escape {n : ℕ} (hn : 4 ≤ n) (core : Finset ℝ) {P t₀ q : ℝ}
    (hP : ∀ a ∈ core, ∃ z : ℤ, a * P = z)
    (hsafe : ∀ a ∈ core, (n : ℝ)⁻¹ ≤ circDist (a * t₀))
    (hq : 0 < circDist (q * P)) :
    ∃ m : ℕ, m ≤ max 1 ⌈2 / (n * circDist (q * P))⌉₊ ∧
      (∀ a ∈ core, (n : ℝ)⁻¹ ≤ circDist (a * (t₀ + m * P))) ∧
      (n : ℝ)⁻¹ ≤ circDist (q * (t₀ + m * P)) := by
  obtain ⟨m, hm, hc⟩ := step_clear hn (q * t₀) (q * P) hq
  refine ⟨m, hm, fun a ha => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hP a ha
    have : a * (t₀ + m * P) = a * t₀ + ((z * m : ℤ) : ℝ) := by
      push_cast; rw [← hz]; ring
    rw [this, circDist_add_int_ag]; exact hsafe a ha
  · have : q * (t₀ + m * P) = q * P * m + q * t₀ := by ring
    rw [this]; exact hc

end LRC.SpecN.PeriodicEscape
