import Mathlib
import Fresh.NStarSixPilot
import Fresh.NStarSixRotation
import Fresh.NStarSixInterior
import Fresh.NStarSixTreeData

/-!
# `NStarK 6`: the assembled region map with the rotation layer (2026-11-29)

New file; nothing existing is edited.  The full sorted level-6 statement with the analytic
families dispatching FIRST, so the data hypotheses cover only their true residues:

* region map (readings `1 ≤ a ≤ b ≤ c ≤ d`):
  - `d > 5·c`: the ladder (`sorted6_fast`, from `NStarK 5`).
  - `c ≥ 25·b`: `fast_interior_big6` (margin-window + contains_arc6 + sweep).
  - `5·b ≤ c < 25·b` strip:
    + `rotation_low6` (a ≥ 5/2, `(b−a)(a+6) ≤ 2a`): window at k = 0.
    + `rotation_high6` (a ≥ 5/2, 4(b−a) ≤ 3a, budget (4a−20)(b−a) ≥ 3a): the walk.
    + residue (a < 5/2, rot-low fails, α > 3/4, or budget fails) → `hfi` (the generated strip;
      hypothesis non-strict `5·b ≤ c` so the c = 5·b boundary is covered).
  - `c < 5·b` cluster: `hct` (c ≤ (5/2)b), `wide_ratio6` (a ≥ 5/2, b ≥ (5/2)a, c ≥ (5/2)b),
    `hmid` (the residue: the generated window-piece tree region + b/a > 2 c-tight bulk).
* `sorted6_full` [L]: the assembled statement.
* `nStarK_six_full` [L]: `NStarK 6` from the three narrowed hypotheses (`nStarK_six_of`).
-/

open Classical

namespace Fresh.NStarSixAssemble

open Fresh Fresh.TailFast Fresh.TailFastLadder Fresh.TailFastLadderSix Fresh.NStarSixWide
  Fresh.NStarSixInterior Fresh.NStarSixRotation Fresh.NStarSixPilot

set_option maxHeartbeats 4000000 in
/-- **The assembled sorted level-6 statement.**  `hfi` is narrowed to `5·b ≤ c < 25·b` (with the
c = 5·b boundary absorbed by the non-strict hypothesis); every analytic family dispatches before
it. -/
theorem sorted6_full
    (hfi : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → 5 * b ≤ c → c < 25 * b → d ≤ 5 * c →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ))
    (hmid : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ 5 * c → c ≤ 5 * b →
      ¬(5 / 2 ≤ a ∧ 5 / 2 * a ≤ b ∧ 5 / 2 * b ≤ c) →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ))
    (hct : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → c ≤ 5 / 2 * b → d ≤ 5 * c →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ))
    {a b c d : ℝ} (h1 : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ClearInRange 6 ({1, a, b, c, d} : Finset ℝ) := by
  rcases le_or_gt d (5 * c) with hslow | hfast
  · rcases le_or_gt (25 * b) c with h25c | hc25'
    · -- c ≥ 25·b: analytic (margin-window + contains_arc6 + sweep)
      exact fast_interior_big6 h1 hab hbc hcd h25c
    · rcases le_or_gt (5 * b) c with hz5 | hz5'
      · -- the strip 5·b ≤ c < 25·b: rotation families dispatch, residue → narrowed hfi
        rcases le_or_gt (5 / 2) a with ha52 | ha52
        · rcases le_or_gt ((b - a) * (a + 6)) (2 * a) with hrl | hrl
          · -- rotation low: analytic
            have he : ({1, a, b, c, d} : Finset ℝ) = insert d ({1, a, b, c} : Finset ℝ) := by
              ext t
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto
            rw [he]
            exact rotation_low6 ha52 hab hrl hbc hz5 hcd
          · rcases le_or_gt (4 * (b - a)) (3 * a) with hsl | hbw
            · rcases le_or_gt (3 * a) ((4 * a - 20) * (b - a)) with hbud' | hbud
              · -- rotation high, forward regime: analytic
                have he : ({1, a, b, c, d} : Finset ℝ) = insert d ({1, a, b, c} : Finset ℝ) := by
                  ext t
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  tauto
                rw [he]
                exact rotation_high6 ha52 hab hsl hbud' hbc hz5 hcd
              · -- residue: budget fails (α-region gap) → narrowed hfi
                exact hfi a b c d h1 hab hbc hcd hz5 hc25' hslow
            · -- residue: α > 3/4 (backward regime unlanded) → narrowed hfi
              exact hfi a b c d h1 hab hbc hcd hz5 hc25' hslow
        · -- a < 5/2: residue → narrowed hfi
          exact hfi a b c d h1 hab hbc hcd hz5 hc25' hslow
      · -- the cluster c < 5·b: hct / wide / hmid
        rcases le_or_gt c (5 / 2 * b) with hcm | hcw
        · exact hct a b c d h1 hab hbc hcd hcm hslow
        · rcases le_or_gt (5 / 2) a with ha52 | ha52
          · rcases le_or_gt (5 / 2 * a) b with hbm | hbw
            · -- wide: analytic
              have he : ({1, a, b, c, d} : Finset ℝ) = insert d ({1, a, b, c} : Finset ℝ) := by
                ext t
                simp only [Finset.mem_insert, Finset.mem_singleton]
                tauto
              rw [he]
              exact wide_ratio6 ha52 hab hbm hbc (le_of_lt hcw) hcd
            · exact hmid a b c d h1 hab hbc hcd hslow (le_of_lt hz5')
                (fun hh => by rcases hh with ⟨_, h2, _⟩; linarith)
          · exact hmid a b c d h1 hab hbc hcd hslow (le_of_lt hz5')
              (fun hh => by rcases hh with ⟨h1, _, _⟩; linarith)
  · exact sorted6_fast h1 hab hbc (by linarith)

#print axioms sorted6_full

set_option maxHeartbeats 4000000 in
/-- **`NStarK 6` from the three narrowed hypotheses** — the shape `nStarK_six` takes once the
residues are discharged (cluster-band trees for `hmid`/`hct`; 4-var strip pieces for `hfi`). -/
theorem nStarK_six_full
    (hfi : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → 5 * b ≤ c → c < 25 * b → d ≤ 5 * c →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ))
    (hmid : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ 5 * c → c ≤ 5 * b →
      ¬(5 / 2 ≤ a ∧ 5 / 2 * a ≤ b ∧ 5 / 2 * b ≤ c) →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ))
    (hct : ∀ a b c d : ℝ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ d → c ≤ 5 / 2 * b → d ≤ 5 * c →
      ClearInRange 6 ({1, a, b, c, d} : Finset ℝ)) :
    NStarK 6 :=
  nStarK_six_of fun a b c d h1 hab hbc hcd => sorted6_full hfi hmid hct h1 hab hbc hcd

#print axioms nStarK_six_full

end Fresh.NStarSixAssemble
