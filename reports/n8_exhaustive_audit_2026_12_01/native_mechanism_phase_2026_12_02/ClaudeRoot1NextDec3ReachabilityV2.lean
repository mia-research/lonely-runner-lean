import ClaudeRoot1NextDec3AssemblyV3

/-!
Rules: 1, 13, 15, 16, 18, 22.

Report-only draft (Claude, 2026-12-03). NOT compiled here; root owns the compiler.
Correction batch after root/reviewer feedback on ReportV3.

* `rn_slow_x3_face`: under `YEntry`, any slow return `7g5 < 17d` with `d ≤ 3`
  forces the x3 clear face `9g3 ≤ 15d` at V = 9/d (arbitrary d; instantiated at
  d = g1, g2 below). The lower face `9d ≤ 9g3` is `d ≤ 3 < 4 ≤ g3`.
* Z entry (Z -> Y): no slow return, no lap 8 at Y, so `YTailOK` is vacuous.
* Corollaries: the tail hypothesis with the x3 face removed (all actual entry
  hypotheses kept), and the X -> Z branch with no tail hypothesis.
-/

namespace N8Review.ClaudeRoot1NextReachability

open Fresh Fresh.Cascade Fresh.Localisation
open N8Review.Parent2529CascadeV3 N8Review.Parent2529Phases
open N8Review.Parent2529CascadeChains
open N8Review.Root1EndpointSlowTransfer N8Review.ClaudeRoot1Dec3Handover
open N8Review.ClaudeRoot1NextSelector N8Review.ClaudeRoot1NextLandingV2
open N8Review.ClaudeRoot1NextTailV2 N8Review.ClaudeRoot1NextAssemblyV2

/-- Slow return under any actual Y entry forces the x3 face at V = 9/d. -/
theorem rn_slow_x3_face {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    {d : ℝ} (hd : d ≤ 3) (hret : 7*g 5 < 17*d) : 9*g 3 ≤ 15*d := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  rcases hE with ⟨h5, _⟩ | ⟨_, _, hz⟩ | ⟨hW, _, _⟩
  · have := h5.1
    linarith
  · exfalso
    linarith
  · have := hW.1
    linarith

/-- Z entry: no slow return at Y, for any d ≤ 3. -/
theorem rn_Z_entry_no_slow {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 15*g 6 < 49*g 5) {d : ℝ} (hd : d ≤ 3) : 17*d ≤ 7*g 5 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  linarith

/-- Z entry: x6 is not on lap 8 at Y. -/
theorem rn_Z_entry_no_lap8 {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 15*g 6 < 49*g 5) : 17*g 6 ≤ 63*g 5 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  linarith

/-- Z entry: the tail requirement holds with no further hypothesis. -/
theorem rn_Z_entry_tailOK {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hz : 15*g 6 < 49*g 5) : YTailOK g := by
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  have n1 := rn_Z_entry_no_slow hp hz h1u
  have n2 := rn_Z_entry_no_slow hp hz h2u
  have n8 := rn_Z_entry_no_lap8 hp hz
  unfold YTailOK
  refine ⟨fun h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> exfalso <;> linarith

/-- V1 clearance with the x3 face removed. -/
def VClear1R (g : Fin 7 → ℝ) : Prop :=
  ¬(15*g 1 < 9*g 4 ∧ 9*g 4 < 17*g 1) ∧ ¬(79*g 1 < 9*g 6 ∧ 9*g 6 < 81*g 1)

/-- V2 clearance with the x3 face removed. -/
def VClear2R (g : Fin 7 → ℝ) : Prop :=
  (9*g 1 ≤ 7*g 2 ∨ g 1 = g 2) ∧
  ¬(15*g 2 < 9*g 4 ∧ 9*g 4 < 17*g 2) ∧ ¬(79*g 2 < 9*g 6 ∧ 9*g 6 < 81*g 2)

/-- `YTailOK` with the x3 faces removed; branch premises unchanged. -/
def YTailOKR (g : Fin 7 → ℝ) : Prop :=
  (7*g 5 < 17*g 1 → VClear1R g) ∧
  (17*g 1 ≤ 7*g 5 → 7*g 5 < 17*g 2 → VClear2R g) ∧
  (17*g 2 ≤ 7*g 5 → 63*g 5 < 17*g 6 → UClear g)

theorem rn_tail_of_reduced {g : Fin 7 → ℝ} (hp : Root1Domain g) (hE : YEntry g)
    (hT : YTailOKR g) : YTailOK g := by
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  unfold YTailOKR VClear1R VClear2R at hT
  obtain ⟨t1, t2, t3⟩ := hT
  unfold YTailOK VClear1 VClear2
  refine ⟨fun h1 => ?_, fun h1c h2 => ?_, t3⟩
  · obtain ⟨a, b⟩ := t1 h1
    exact ⟨rn_slow_x3_face hp hE h1u h1, a, b⟩
  · obtain ⟨a, b, c⟩ := t2 h1c h2
    exact ⟨a, rn_slow_x3_face hp hE h2u h2, b, c⟩

/-- Residual family with the x3 face eliminated from the tail hypothesis. -/
theorem rn_residual_cascade_fixes_R {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hnX : ¬ XClear g) (hY : YEntry g → YTailOKR g) :
    CascadeFixes (readings g) (1/8) :=
  rn_residual_cascade_fixes hp hR hnX (fun hE => rn_tail_of_reduced hp hE (hY hE))

theorem rn_root1_cascade_fixes_ext_R {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (h : ReachesX g → ¬ XClear g → YEntry g → YTailOKR g) :
    CascadeFixes (readings g) (1/8) :=
  rn_root1_cascade_fixes_ext hp
    (fun hR hX hE => rn_tail_of_reduced hp hE (h hR hX hE))

/-- The X -> Z branch (`¬X5Band ∧ ZBand` at X) needs no tail hypothesis. -/
theorem rn_residual_Z_branch_fixes {g : Fin 7 → ℝ} (hp : Root1Domain g)
    (hR : ReachesX g) (hnX : ¬ XClear g) (h5 : ¬ X5Band g) (hZ : ZBand g) :
    CascadeFixes (readings g) (1/8) := by
  have hb := hp
  rcases hb with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12,h23⟩
  apply rn_residual_cascade_fixes hp hR hnX
  intro hE
  rcases hE with ⟨h5', _⟩ | ⟨_, _, hz⟩ | ⟨hW, _, _⟩
  · exact (h5 h5').elim
  · exact rn_Z_entry_tailOK hp hz
  · exfalso
    have a := hZ.2
    have b := hW.1
    linarith

#print axioms rn_slow_x3_face
#print axioms rn_Z_entry_no_slow
#print axioms rn_Z_entry_no_lap8
#print axioms rn_Z_entry_tailOK
#print axioms rn_tail_of_reduced
#print axioms rn_residual_cascade_fixes_R
#print axioms rn_root1_cascade_fixes_ext_R
#print axioms rn_residual_Z_branch_fixes

end N8Review.ClaudeRoot1NextReachability
