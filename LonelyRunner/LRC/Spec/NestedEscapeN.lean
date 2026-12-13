import LonelyRunner.LRC.Spec.ArrangementGridN

set_option linter.style.longLine false

/-!
# Lattice walks: frozen readings and nested escape, every order `n ≥ 4` (E1087)

At the instants `t_j = t₀ + j τ` a reading `q` has phase `q t₀ + j (q τ)`: a walk on the circle with step `qτ`.
At order six with `τ = 1/b` (in units `t`), these are the instants where the reading `b` has a fixed phase.

* `frozen` — if `qτ` is an integer the phase does not move: `q` is clear at every `t_j` iff it is clear at `t₀`.
* `nested_escape` — two walks `x₀ + jα`, `y₀ + jβ`.  Take `q` with `|qα − z| ≤ ε` (`z ∈ ℤ`) and `circDist (qβ) > 0`,
  and `K = max 1 ⌈2/(n · circDist (qβ))⌉`.  If `x₀` is clear with margin `K ε`, some `k ≤ K` has both walks clear
  at step `k q`.
* `multi_escape`, `three_escape` — any finite set of walks sharing a return time `Q`, plus one walk not
  locked at `Q`: one step `k Q`, `k ≤ K`, clears them all (margins `K ε i`).

No `sorry`, no `native_decide`, no new axioms.
-/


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


/-- Many returning walks and one moving walk.  A common return time `Q` of the walks `x i + j α i`
(`|Q α i − z i| ≤ ε i`, `i ∈ S`), the walk `y₀ + j β` not locked at `Q`, and each `x i` clear with margin `K ε i`
give one step `k Q`, `k ≤ K`, at which every walk is clear.  Three walks is `S.card = 2`. -/
theorem multi_escape {ι : Type*} {n : ℕ} (hn : 4 ≤ n) (S : Finset ι) (x α ε : ι → ℝ) (z : ι → ℤ)
    (y₀ β : ℝ) (Q : ℕ) (hret : ∀ i ∈ S, |Q * α i - z i| ≤ ε i) (hβ : 0 < circDist (Q * β))
    (hx : ∀ i ∈ S, (n : ℝ)⁻¹ + (max 1 ⌈2 / (n * circDist (Q * β))⌉₊ : ℕ) * ε i ≤ circDist (x i)) :
    ∃ k : ℕ, k ≤ max 1 ⌈2 / (n * circDist (Q * β))⌉₊ ∧
      (∀ i ∈ S, (n : ℝ)⁻¹ ≤ circDist (x i + ((k * Q : ℕ) : ℝ) * α i)) ∧
      (n : ℝ)⁻¹ ≤ circDist (y₀ + ((k * Q : ℕ) : ℝ) * β) := by
  set K := max 1 ⌈2 / (n * circDist (Q * β))⌉₊
  obtain ⟨k, hk, hy⟩ := step_clear hn y₀ (Q * β) hβ
  refine ⟨k, hk, fun i hi => ?_, ?_⟩
  · have e : x i + ((k * Q : ℕ) : ℝ) * α i = (x i + k * (Q * α i - z i)) + ((z i * k : ℤ) : ℝ) := by
      push_cast; ring
    rw [e, circDist_add_int_ag]
    have h1 := circDist_sub_abs_le (x i) (k * (Q * α i - z i))
    have hk' : (k : ℝ) ≤ K := by exact_mod_cast hk
    have hε0 : 0 ≤ ε i := le_trans (abs_nonneg _) (hret i hi)
    have h2 : |(k : ℝ) * (Q * α i - z i)| ≤ K * ε i := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)]
      exact mul_le_mul hk' (hret i hi) (abs_nonneg _) (by positivity)
    have := hx i hi
    linarith
  · have e : y₀ + ((k * Q : ℕ) : ℝ) * β = Q * β * k + y₀ := by push_cast; ring
    rw [e]; exact hy

/-- Three walks: two returning, one moving. -/
theorem three_escape {n : ℕ} (hn : 4 ≤ n) (x₁ α₁ x₂ α₂ y₀ β : ℝ) (Q : ℕ) (z₁ z₂ : ℤ) {ε₁ ε₂ : ℝ}
    (h₁ : |Q * α₁ - z₁| ≤ ε₁) (h₂ : |Q * α₂ - z₂| ≤ ε₂) (hβ : 0 < circDist (Q * β))
    (hx₁ : (n : ℝ)⁻¹ + (max 1 ⌈2 / (n * circDist (Q * β))⌉₊ : ℕ) * ε₁ ≤ circDist x₁)
    (hx₂ : (n : ℝ)⁻¹ + (max 1 ⌈2 / (n * circDist (Q * β))⌉₊ : ℕ) * ε₂ ≤ circDist x₂) :
    ∃ k : ℕ, k ≤ max 1 ⌈2 / (n * circDist (Q * β))⌉₊ ∧
      (n : ℝ)⁻¹ ≤ circDist (x₁ + ((k * Q : ℕ) : ℝ) * α₁) ∧
      (n : ℝ)⁻¹ ≤ circDist (x₂ + ((k * Q : ℕ) : ℝ) * α₂) ∧
      (n : ℝ)⁻¹ ≤ circDist (y₀ + ((k * Q : ℕ) : ℝ) * β) := by
  obtain ⟨k, hk, hS, hy⟩ := multi_escape (ι := Fin 2) hn Finset.univ ![x₁, x₂] ![α₁, α₂] ![ε₁, ε₂]
    ![z₁, z₂] y₀ β Q (by intro i _; fin_cases i; exacts [h₁, h₂]) hβ (by intro i _; fin_cases i; exacts [hx₁, hx₂])
  exact ⟨k, hk, by simpa using hS 0 (by simp), by simpa using hS 1 (by simp), hy⟩

end LRC.SpecN.NestedEscape
