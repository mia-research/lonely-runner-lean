import Fresh.Cascade
import Fresh.Localisation

/-!
Rules: 1, 7, 8, 13, 15, 16, 18, 20, 22.

Report-only formalization draft for the single existing parent
(2,2,3,5,7,25). This file is deliberately outside Fresh/ and has not
been run by Lean. It contains no `sorry`; root owns compiler validation.
The scalar coordinate R is scaled time: physical t = R/8.
-/

namespace N8Review.Parent2529CascadeV3

open Fresh Fresh.Cascade Fresh.Localisation

def Parent (g : Fin 7 → ℝ) : Prop :=
  g 0 = 1 ∧
  2 ≤ g 1 ∧ g 1 ≤ 3 ∧
  2 ≤ g 2 ∧ g 2 ≤ 3 ∧
  3 ≤ g 3 ∧ g 3 ≤ 4 ∧
  5 ≤ g 4 ∧ g 4 ≤ 6 ∧
  7 ≤ g 5 ∧ g 5 ≤ 8 ∧
  25 ≤ g 6 ∧ g 6 ≤ 26 ∧
  g 1 ≤ g 2

noncomputable def readings (g : Fin 7 → ℝ) : Finset ℝ :=
  Finset.univ.image g

theorem reading_mem (g : Fin 7 → ℝ) (i : Fin 7) : g i ∈ readings g :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem reading_index_of_mem {g : Fin 7 → ℝ} {d : ℝ} (hd : d ∈ readings g) :
    ∃ i : Fin 7, g i = d := by
  rcases Finset.mem_image.mp hd with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- Translate a strict scaled bad zone into the framework's actual `InWay`. -/
theorem inWay_of_scaled_zone {d R : ℝ} {z : ℤ}
    (hlo : (z : ℝ) - 1/8 < d * (R/8))
    (hhi : d * (R/8) < (z : ℝ) + 1/8) :
    InWay d (R/8) := by
  change distInt (d * (R/8)) < 1/8
  apply lt_of_le_of_lt (Fresh.Cascade.distInt_le _ z)
  rw [abs_lt]
  constructor <;> linarith

/-- Translate a closed scaled clear gap into the framework clearance fact. -/
theorem clear_of_scaled_gap {d R : ℝ} {z : ℤ}
    (hlo : (z : ℝ) + 1/8 ≤ d * (R/8))
    (hhi : d * (R/8) ≤ (z : ℝ) + 7/8) :
    (1/8 : ℝ) ≤ distInt (d * (R/8)) :=
  Fresh.Localisation.clear_of_window z hlo hhi

/-- Source next-opening formula in the R=8t normalization. -/
theorem nextOpening_scaled_lap {d R : ℝ} {z : ℤ}
    (hphase : |d * (R/8) - z| < 1/8) :
    nextOpening d (R/8) = ((z : ℝ) + 1/8) / d :=
  Fresh.Cascade.nextOpening_eq hphase

/-- Exact parent inequality: at E, an active x4 opening strictly outruns
the competing top opening. In particular, the tied-setter face is empty. -/
theorem x4_opening_dominates_top {g : Fin 7 → ℝ} (hp : Parent g) :
    11 * g 4 < 3 * g 6 := by
  rcases hp with ⟨_, _, _, _, _, _, _, _, h4u, _, _, h6l, _, _⟩
  nlinarith

/-- Reachability elimination at A: after x4 blocks at E, x3 is clear at A. -/
theorem x3_clear_after_A {g : Fin 7 → ℝ} (hp : Parent g)
    (hA : 7 * g 5 < 9 * g 4) :
    9 * g 3 / g 4 < 7 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h4 : (0 : ℝ) < g 4 := by
    linarith [h4l]
  apply (div_lt_iff₀ h4).2
  nlinarith [h3u,h5l,hA]

/-- Reachability elimination at H: after x4 blocks at F, x3 is clear at H. -/
theorem x3_clear_after_H {g : Fin 7 → ℝ} (hp : Parent g)
    (hH : 7 * g 6 < 33 * g 4) :
    9 * g 3 / g 4 < 7 := by
  rcases hp with ⟨h0,h1l,h1u,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u,h12⟩
  have h4 : (0 : ℝ) < g 4 := by
    linarith [h4l]
  apply (div_lt_iff₀ h4).2
  nlinarith [h3u,h6l,hH]

/-- Actual native move when the chosen setter's opening dominates every
blocked reading. Unlike the unique-blocker special case, this allows
several simultaneous blockers and is used at E when x4 and x6 are both
in the way. -/
theorem parent_move_of_latest_candidate {g : Fin 7 → ℝ} {R T : ℝ}
    (k : Fin 7)
    (hblocked : InWay (g k) (R/8))
    (hmax : ∀ d ∈ readings g, InWay d (R/8) →
      nextOpening d (R/8) ≤ T/8)
    (hopen : nextOpening (g k) (R/8) = T/8) :
    IsMove (readings g) (R/8) (T/8) := by
  refine Or.inr ⟨g k, reading_mem g k, hblocked, ?_, hmax⟩
  exact hopen.symm

/-- A concrete `IsMove` witness on these seven stored readings, with a
single blocked reading. The hypotheses expose the phase/max obligations
which the branch-specific arithmetic must discharge. -/
theorem parent_move_of_unique_blocker {g : Fin 7 → ℝ} {R T : ℝ}
    (k : Fin 7)
    (hblocked : InWay (g k) (R/8))
    (hunique : ∀ d ∈ readings g, InWay d (R/8) → d = g k)
    (hopen : nextOpening (g k) (R/8) = T/8) :
    IsMove (readings g) (R/8) (T/8) := by
  apply parent_move_of_latest_candidate k hblocked ?_ hopen
  intro d hd hway
  rw [hunique d hd hway, hopen]

/-- The witnessed move is the actual deterministic step (not a proxy
landing). -/
theorem parent_step_eq_of_move {g : Fin 7 → ℝ} {R T : ℝ}
    (hm : IsMove (readings g) (R/8) (T/8)) :
    step (readings g) (R/8) = T/8 := by
  exact (Fresh.Cascade.isMove_unique hm
    (Fresh.Cascade.isMove_step (readings g) (R/8))).symm

/-- A clear phase is a fixed point of this exact cascade step. -/
theorem parent_step_eq_of_clear {g : Fin 7 → ℝ} {R : ℝ}
    (hclear : ∀ i : Fin 7, ¬ InWay (g i) (R/8)) :
    step (readings g) (R/8) = R/8 := by
  have hm : IsMove (readings g) (R/8) (R/8) := by
    apply Or.inl
    constructor
    · intro d hd
      obtain ⟨i, rfl⟩ := reading_index_of_mem hd
      exact hclear i
    · rfl
  exact (Fresh.Cascade.isMove_unique hm
    (Fresh.Cascade.isMove_step (readings g) (R/8))).symm

/-!
Remaining formal work is intentionally not hidden behind a placeholder:
derive the per-branch coordinate phases and maximum-opening inequalities
from `Parent`, then instantiate `parent_move_of_unique_blocker` and
`parent_step_eq_of_clear` for E/A/F/H/G. No accepted parent-level theorem
is stated until those inputs have been discharged and this draft is
compiled with its axioms inspected.
-/

#print axioms x4_opening_dominates_top
#print axioms x3_clear_after_A
#print axioms x3_clear_after_H
#print axioms parent_move_of_latest_candidate
#print axioms parent_move_of_unique_blocker
#print axioms parent_step_eq_of_move
#print axioms parent_step_eq_of_clear
#print axioms reading_mem
#print axioms reading_index_of_mem
#print axioms inWay_of_scaled_zone
#print axioms clear_of_scaled_gap
#print axioms nextOpening_scaled_lap

end N8Review.Parent2529CascadeV3
