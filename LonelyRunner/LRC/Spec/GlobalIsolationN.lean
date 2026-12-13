import LonelyRunner.LRC.Cascade.SmallOrders

/-!
# Global isolation from any lonely instant, at every order (E1085)

At order `n`, readings positive with `1 ∈ ds`.  If `ds` is lonely at some positive instant `s`, the cascade
from `t = 1/n` reaches a fixed point `t_N ≤ s`; `ds` is lonely at `t_N`, and no positive lonely instant comes
before it.  No bound on `s` is assumed: at order six the first lonely instant can lie beyond `R = 5`
(E1066), so `Landed6` (which asks for `t_N < 5/6`) is not the form needed there.

* `one_sixth_le` — with `1 ∈ ds`, a positive lonely instant is at least `1/n`.
* `isolated_of_lonely` — the cascade's landing, from one positive lonely instant.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option linter.style.longLine false

namespace LRC.SpecN.GlobalIsolation

open ConstructionN MomentIterationN ChainBounds

variable {n : ℕ} [Fact (2 ≤ n)]

/-- The cascade from `t = 1/n` lands: a fixed point, lonely, and the first positive lonely time. -/
def Isolated (n : ℕ) (ds : Finset ℝ) : Prop :=
  ∃ N : ℕ, move n ds ((move n ds)^[N] (1 / (n * 1))) = (move n ds)^[N] (1 / (n * 1)) ∧
    Lonely n ds ((move n ds)^[N] (1 / (n * 1))) ∧
    ∀ s, 0 < s → Lonely n ds s → (move n ds)^[N] (1 / (n * 1)) ≤ s

/-- With the reading `1` present, a positive lonely instant is at least `1/n`. -/
theorem inv_le_of_lonely {ds : Finset ℝ} (h1 : (1 : ℝ) ∈ ds) {s : ℝ} (hs : 0 < s)
    (hl : Lonely n ds s) : 1 / (n * 1) ≤ s := by
  have hc := hl 1 h1
  rw [one_mul] at hc
  rw [mul_one, one_div]
  by_contra hlt
  push Not at hlt
  have hn : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) (Fact.out : 2 ≤ n))
  have hs1 : s < 1 := lt_trans hlt (inv_lt_one_of_one_lt₀ hn)
  have hf : Int.fract s = s := Int.fract_eq_self.mpr ⟨hs.le, hs1⟩
  have : circDist s ≤ s := by unfold circDist; rw [hf]; exact min_le_left _ _
  linarith

/-- **Global isolation from one lonely instant.**  The cascade from `t = 1/n` lands at the first positive
lonely time, at or before `s`. -/
theorem isolated_of_lonely {ds : Finset ℝ} (hpos : ∀ d ∈ ds, 0 < d) (h1 : (1 : ℝ) ∈ ds) {s : ℝ}
    (hs : 0 < s) (hl : Lonely n ds s) :
    Isolated n ds ∧ ∃ N : ℕ, (move n ds)^[N] (1 / (n * 1)) ≤ s ∧
      move n ds ((move n ds)^[N] (1 / (n * 1))) = (move n ds)^[N] (1 / (n * 1)) := by
  have hb := inv_le_of_lonely h1 hs hl
  have hcap := iterate_le_of_lonely (n := n) hpos hl hb
  have hn0 : (0 : ℝ) < 1 / (n * 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) (Fact.out : 2 ≤ n))
    positivity
  obtain ⟨N, hfix⟩ := exists_fixed_of_capped (n := n) hpos hn0 hcap
  have hfirst := first_isolation_of_fixed (n := n) hpos h1 N hfix
  exact ⟨⟨N, hfix, hfirst.1, hfirst.2⟩, N, hcap N, hfix⟩

/-- At order six, in the units `R = 6t` of the order-six modules: a lonely `R ≥ 1` gives the landing. -/
theorem isolated_six_of_clear {ds : Finset ℝ} (hpos : ∀ d ∈ ds, 0 < d) (h1 : (1 : ℝ) ∈ ds) {R : ℝ}
    (hR : 0 < R) (hl : Lonely 6 ds (R / 6)) : Isolated 6 ds :=
  haveI : Fact (2 ≤ 6) := ⟨by norm_num⟩
  (isolated_of_lonely hpos h1 (by positivity) hl).1

end LRC.SpecN.GlobalIsolation
