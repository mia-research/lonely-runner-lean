import LonelyRunner.LRC.Spec.ArrangementGridN

/-!
# Lattice walks: frozen readings and nested escape, every order `n ≥ 4` (E1087)

At the instants `t_j = t₀ + j τ` a reading `q` has phase `q t₀ + j (q τ)`: a walk on the circle with step `qτ`.
At order six with `τ = 1/b` (in units `t`), these are the instants where the reading `b` has a fixed phase.

* `frozen` — if `qτ` is an integer the phase does not move: `q` is clear at every `t_j` iff it is clear at `t₀`.
* `nested_escape` — two walks `x₀ + jα`, `y₀ + jβ`.  Take `q` with `|qα − z| ≤ ε` (`z ∈ ℤ`) and `circDist (qβ) > 0`,
  and `K = max 1 ⌈2/(n · circDist (qβ))⌉`.  If `x₀` is clear with margin `K ε`, some `k ≤ K` has both walks clear
  at step `k q`.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option linter.style.longLine false

namespace LRC.SpecN.NestedEscape

open LRC.SpecN.ArrangementGrid

theorem frozen {q t₀ τ : ℝ} (z : ℤ) (hz : q * τ = z) (j : ℕ) :
    circDist (q * (t₀ + j * τ)) = circDist (q * t₀) := by
  have : q * (t₀ + j * τ) = q * t₀ + ((z * j : ℤ) : ℝ) := by push_cast; rw [← hz]; ring
  rw [this, circDist_add_int_ag]

theorem nested_escape {n : ℕ} (hn : 4 ≤ n) (x₀ y₀ α β : ℝ) (q : ℕ) (z : ℤ) {ε : ℝ}
    (hε : |q * α - z| ≤ ε) (hβ : 0 < circDist (q * β))
    (hx : (n : ℝ)⁻¹ + (max 1 ⌈2 / (n * circDist (q * β))⌉₊ : ℕ) * ε ≤ circDist x₀) :
    ∃ k : ℕ, k ≤ max 1 ⌈2 / (n * circDist (q * β))⌉₊ ∧
      (n : ℝ)⁻¹ ≤ circDist (x₀ + ((k * q : ℕ) : ℝ) * α) ∧
      (n : ℝ)⁻¹ ≤ circDist (y₀ + ((k * q : ℕ) : ℝ) * β) := by
  set K := max 1 ⌈2 / (n * circDist (q * β))⌉₊
  obtain ⟨k, hk, hy⟩ := step_clear hn y₀ (q * β) hβ
  refine ⟨k, hk, ?_, ?_⟩
  · have e : x₀ + ((k * q : ℕ) : ℝ) * α = (x₀ + k * (q * α - z)) + ((z * k : ℤ) : ℝ) := by
      push_cast; ring
    rw [e, circDist_add_int_ag]
    have h1 := circDist_sub_abs_le x₀ (k * (q * α - z))
    have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) hε
    have h2 : |(k : ℝ) * (q * α - z)| ≤ K * ε := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)]
      exact mul_le_mul hk' hε (abs_nonneg _) (by positivity)
    linarith
  · have e : y₀ + ((k * q : ℕ) : ℝ) * β = q * β * k + y₀ := by push_cast; ring
    rw [e]; exact hy

end LRC.SpecN.NestedEscape
