import Root1USlowReturnRollingDec3V2

/-!
Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

Report-only draft (Claude, 2026-12-04, Actual Remaining Work item 2, task
RW2 actual U entry). NOT compiled here; root owns the compiler.

Actual U entry. Hypotheses are the FULL actual prefix only: `Root1Domain`,
`ReachesX` (7 < g5, AReached = E ∨ F, route = A-direct ∨ G), `YEntry`
(X5 / Z / W), and U activity `63g5 < 17g6`. Nothing is assumed about the entry.

  * Z entry + U impossible (945g6 < 3087g5 < 833g6).
  * X5 entry + U impossible on every actual route:
      E, A-direct: 735g5 < 1215g3 < 729g5;
      F, A-direct: 49g6 < 297g3 and 315g3 < 51g6 (5145 > 5049 after scaling);
      G:           7g6 < 41g3 and 105g3 < 17g6 (735 > 697).
  * W entry + U: G gives 385g3 < 63g6 < 369g3; F with A-direct gives
      2695g3 < 441g6 < 2673g3. Hence route A-direct and the E guard 7g5 < 9g4.
  * Payoff: at any slow landing 9/s with 17s ≤ 7g5 (s clear at Y) and
    7g6 < 65s (s active at U), 17s < 9g4 (E guard) and 9g4 < (135/7)s ≤ 23s
    (actual U x4 face 65g4 ≤ 15g6), so x4 is clear on lap 2.
Conditional pieces only; NOT Root1 closure. No counting or covering bridge.
-/

namespace N8Review.ClaudeRoot1UEntry

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3
open N8Review.Parent2529Phases
open N8Review.Root1ResidualJoinDec3V3
open N8Review.Root1EndpointSlowTransfer
open N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector
open N8Review.ClaudeRoot1NextAssemblyV2
open N8Review.ClaudeRoot1NextReachability
open N8Review.ClaudeRoot1NextTailV2
open N8Review.Root1Cell0RollingDec3V2
open N8Review.Root1USlowReturnRollingDec3V2

/-- With U active, the X5 entry band is excluded on every actual route. -/
theorem ue_U_not_X5 {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hU : 63*g 5 < 17*g 6) : ¬ X5Band g := by
  intro h5
  have x5 : 15*g 3 < 9*g 5 := h5.1
  obtain ⟨h7, hA, hroute⟩ := hR
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases hroute with ⟨r1, r2⟩ | ⟨q1, q2, q3⟩
  · rcases hA with hE | ⟨f1, f2, f3⟩
    · linarith
    · linarith
  · linarith

/-- With U active, the Z entry is excluded. -/
theorem ue_U_not_Z {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hU : 63*g 5 < 17*g 6) (hz : 15*g 6 < 49*g 5) : False := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  linarith

/-- The actual U entry: W band, not X5, route A-direct, and the E guard. -/
theorem ue_U_entry {g : Fin 7 → ℝ} (hp : Root1Domain g) (hR : ReachesX g)
    (hE : YEntry g) (hU : 63*g 5 < 17*g 6) :
    WBand g ∧ ¬ X5Band g ∧ (7*g 4 < 9*g 3 ∧ g 3 < g 4) ∧ 7*g 5 < 9*g 4 := by
  have hn5 := ue_U_not_X5 hp hR hU
  have hp0 := hp
  obtain ⟨h7, hA, hroute⟩ := hR
  rcases hE with ⟨h5, _⟩ | ⟨_, _, hz⟩ | ⟨hW, _, _⟩
  · exact (hn5 h5).elim
  · exact (ue_U_not_Z hp0 hU hz).elim
  · have w1 : 55*g 3 < 9*g 6 := hW.1
    rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
    rcases hroute with hAd | ⟨q1, q2, q3⟩
    · have a1 : 7*g 4 < 9*g 3 := hAd.1
      rcases hA with hEg | ⟨f1, f2, f3⟩
      · exact ⟨hW, hn5, hAd, hEg⟩
      · exfalso
        linarith
    · exfalso
      linarith

/-- x4 is clear (lap 2) at any slow landing 9/s after the actual U event,
when s was clear at Y and active at U. -/
theorem ue_slow_x4_clear {g : Fin 7 → ℝ} {s : ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hE : YEntry g) (hU : 63*g 5 < 17*g 6)
    (hsY : 17*s ≤ 7*g 5) (hslow : 7*g 6 < 65*s) :
    (1/8:ℝ) ≤ distInt (g 4*(9/s/8)) := by
  have h4U : 65*g 4 ≤ 15*g 6 := actual_Y_entry_U_x4_clear hR hE hU
  have hEg : 7*g 5 < 9*g 4 := (ue_U_entry hp hR hE hU).2.2.2
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have hs : (0:ℝ) < s := by linarith
  have hlo : 17*s ≤ 9*g 4 := by linarith
  have hhi : 9*g 4 ≤ 23*s := by linarith
  apply ratio_clear hs 2 <;> norm_num <;> linarith

/-- V1 landing (s = g1): x1 active at U, x2 clear at Y. -/
theorem ue_V1_x4_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hE : YEntry g) (h2Y : 17*g 2 ≤ 7*g 5)
    (hU : 63*g 5 < 17*g 6) (hslow1 : 7*g 6 < 65*g 1) :
    (1/8:ℝ) ≤ distInt (g 4*(9/g 1/8)) := by
  have h1Y : 17*g 1 ≤ 7*g 5 := by
    rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
    linarith
  exact ue_slow_x4_clear hp hR hE hU h1Y hslow1

/-- V2 landing (s = g2): x2 active at U. Only the x4 reader is stated; the
fresh x1 at V2 is NOT paid here. -/
theorem ue_V2_x4_clear {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hE : YEntry g) (h2Y : 17*g 2 ≤ 7*g 5)
    (hU : 63*g 5 < 17*g 6) (hslow2 : 7*g 6 < 65*g 2) :
    (1/8:ℝ) ≤ distInt (g 4*(9/g 2/8)) :=
  ue_slow_x4_clear hp hR hE hU h2Y hslow2

#print axioms ue_U_not_X5
#print axioms ue_U_not_Z
#print axioms ue_U_entry
#print axioms ue_slow_x4_clear
#print axioms ue_V1_x4_clear
#print axioms ue_V2_x4_clear

end N8Review.ClaudeRoot1UEntry
