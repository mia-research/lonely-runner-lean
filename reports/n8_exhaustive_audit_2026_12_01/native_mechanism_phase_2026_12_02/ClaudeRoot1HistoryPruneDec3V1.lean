import ClaudeRoot1X4FreshRollingDec3PhaseV1

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03, Actual Remaining Work item 2). NOT
compiled here; root owns the compiler.

Pruning current Root1 tail windows with the ACTUAL prefix `ReachesX`
(7 < g5 ∧ AReached ∧ route), AReached = E: 7g5 < 9g4  ∨
F: 31g5 < 9g6 < 33g5 ∧ 7g6 < 33g4. All windows below are excluded on the
whole actual branch named, not merely on a box:
  * ReachesX → 5 < g4 (E: 9g4 > 49; F: 33g4 > 175).
  * fresh V1f (X1W): ReachesX → ¬F6c (x6 lap 14)        [root derivation]
  * fresh V1f (X1W): ReachesX → 9g5 ≤ 31g1 (no x5 lap 4)
  * X4: ReachesX → ¬X6Wb (no x6 lap 11 at X4)
  * X4: E branch → ¬X5W (no x5 lap 3 at X4 on E)
  * recapture V1: ReachesX → ¬W4a under the V1 selector (its only point
    g4 = 5 contradicts 5 < g4)
  * fresh, E branch: 343 < 153g1 (the old bound returns on E only).
-/

namespace N8Review.ClaudeRoot1HistoryPrune

open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1RollingV2Phase N8Review.ClaudeRoot1RollingV1Landing
open N8Review.ClaudeRoot1X4Phase N8Review.ClaudeRoot1X4FreshPhase

theorem hp_g4_gt5 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g) :
    5 < g 4 := by
  obtain ⟨h7, hA, _⟩ := hR
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases hA with hE | ⟨f1, f2, f3⟩
  · linarith
  · linarith

theorem hp_fresh_E_g1 {g : Fin 7 → ℝ} (h7 : 7 < g 5) (hE : 7*g 5 < 9*g 4)
    (hw : X1W g) : 343 < 153*g 1 := by
  have hw1 : 7*g 4 < 17*g 1 := hw.1
  linarith

theorem hp_fresh_no_F6c {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hw : X1W g) : ¬ F6c g := by
  intro hc
  have c1 : 111*g 1 < 9*g 6 := hc.1
  have hw1 : 7*g 4 < 17*g 1 := hw.1
  obtain ⟨h7, hA, _⟩ := hR
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases hA with hE | ⟨f1, f2, f3⟩
  · linarith
  · linarith

theorem hp_fresh_x5 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hw : X1W g) : 9*g 5 ≤ 31*g 1 := by
  have hw1 : 7*g 4 < 17*g 1 := hw.1
  obtain ⟨h7, hA, _⟩ := hR
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases hA with hE | ⟨f1, f2, f3⟩
  · linarith
  · by_contra h
    have h' : 31*g 1 < 9*g 5 := lt_of_not_ge h
    linarith

theorem hp_no_X6Wb {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g) :
    ¬ X6Wb g := by
  intro hb
  have b1 : 87*g 4 < 17*g 6 := hb.1
  obtain ⟨h7, hA, _⟩ := hR
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases hA with hE | ⟨f1, f2, f3⟩
  · linarith
  · linarith

theorem hp_E_no_X5W {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : 7*g 5 < 9*g 4) :
    ¬ X5W g := by
  intro h5
  have a : 23*g 4 < 17*g 5 := h5.1
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  linarith

theorem hp_recap_no_W4a {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hb1 : B1 g) (s4 : B4 g → 17*g 1 ≤ 9*g 4) : ¬ W4a g := by
  intro hw
  have ht := rv_V1_x4a_tie hp hb1 s4 hw
  have h5 := hp_g4_gt5 hp hR
  linarith [ht.1]

#print axioms hp_g4_gt5
#print axioms hp_fresh_E_g1
#print axioms hp_fresh_no_F6c
#print axioms hp_fresh_x5
#print axioms hp_no_X6Wb
#print axioms hp_E_no_X5W
#print axioms hp_recap_no_W4a

end N8Review.ClaudeRoot1HistoryPrune
