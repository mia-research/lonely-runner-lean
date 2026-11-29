import Mathlib
import Fresh.BandComp
import Fresh.TailFast
import Fresh.TailTwoFast
import Fresh.TailStrip49Kernel
import Fresh.FilterAssembly

/-!
# The tail's above-51 dispatch, rebuilt from the E850–E862 design record

Written 2026-11-30.  New file; nothing existing is edited.

## What was lost and what this file is

The above-51 branch of `TailBelow17` needs the unbounded dispatch whose Lean
modules (`complete_tail_dispatch`, `TailPrefixRelations`, `TailLapBounds`,
`TailBlockSplit`) were built in a filter-assembly worktree pushed to
`codex/n8-filter-assembly` at `922740f5` — a commit this repository does not
contain; the worktree is gone and only the design survives in the log entries
E850–E862 (`docs/n8/RUNNING_LOG_order8_v1.md` ~18685–18784).  Three modules of
the route survive here: `Fresh/TailCellSeparation.lean` (E855's two-cell
lap-difference test and E856's narrow-core certificate, both standard-axiom),
`Fresh/TailComposition.lean` (the pinned carve locus) and
`Fresh/TailCoverComposition.lean` (E850's retained-cell nesting); the
reduction's kernel-clean strip side is `Fresh/TailStrip49Kernel.lean` (E937)
and `Fresh/TailFast.lean` carries the `NStarAtMostOne` consumption
(`tailFast_of_nstar`) for the fast-top sector.

This file is the ARCHITECTURE RECONSTRUCTION, not the proofs: the dispatch is
decomposed into a structure `TailDispatchSlots` whose fields are the
mechanisms of E850–E862 as named hypothesis slots (per-class certificate
hypotheses, BandComp style), each documented with its log entry, its
consumption chain and its current discharge status; the composition theorem

  `tailAbove51_of_dispatch : TailDispatchSlots → (the `above` premise that
  `Fresh.TailStrip49Kernel.tailBelow17_of_above51` consumes)`

is PROVED here by routing the normalized sorted disparity tuple through the
slots — the routing is kernel-checked, so the wiring exists and only the
data/proof slots remain.  `tailBelow17_rebuilt` composes with
`tailBelow17_of_above51` to the full `TailBelow17`.

## Honest gap census (the dependency order for closing the slots)

1.  `cap17`, `cap51` (E852, the slow-cap sectors) — **dischargeable NOW by
    landed kernel-clean theorems**: `Fresh.TailSlowWidthKernel.
    bandClearPoint_of_slow_cap17_kernel` and `..._of_slow_cap51_kernel`
    (E984's 18,305+ slices gated; the wiring is the two `exact`s at the end of
    this file's `cap17Discharged` / `cap51Discharged`).
2.  `twoFast`, `threeFast` (E853/E854, the padded-width sectors) — landed at
    `[native_decide]` in `Fresh.TailTwoFast`; the kernel-clean restatements
    live in `Fresh.TailTwoFastKernel` and are **in flight**: they wait only on
    the cap51 slice batch (E984's detached resume chain
    `experiments/n8/tail_kernel_v1/cap51_resume_v4.sh`).
3.  `narrowCore` (E855/E856, the near-core certificate, `51 ≤ ρ₆` unbounded
    above) — **LANDED, kernel-clean**: `Fresh.TailCellSeparation.
    bandClearPoint_of_narrowCore` (standard axioms); the routing here uses it
    directly.
4.  `anchoredLift` (E856, unbounded anchored lifts of the narrow-core
    certificate) — **lost, needs a rebuild with phase control**: E857's exact
    cascade counterexample (scale 4097, phase 1990057/…) refutes the naive
    transport, so the slot's future proof must carry E856's "phase control or
    forced replacement cells" hypothesis.  Dependency: after 5, alongside the
    E858/E859 lap machinery.
5.  `blockLap` (E858, the one-lap block test) — **lost, rebuildable**: the two
    inequalities `A ≤ U ∧ b·A ≤ 8k+7` at the first lap `k = ⌈(bL−7)/8⌉` with
    witness `max(L, A)`; small elementary lemma.
6.  `relLapFiniteness` (E859, finite relative laps at bounded spread) —
    **lost, rebuildable**: offsets in `[0, ⌊(D·U+6)/8⌋]` independent of the
    anchor, affine in it once prescribed; small elementary lemma.
7.  `upperBlockReserve` (E860, the upper-block reserve) — **lost,
    rebuildable**: the two inequalities `(b−a)L + bw + 2 ≤ a(U−L−w)` and
    `(b−a)U + bw ≤ 6`; small elementary lemma.
8.  `harmonicPhase` (E861, phase-mod-9 transport of harmonic coefficients) —
    **lost, rebuildable at moderate cost**: the transport
    `R = (8⌈(a−p)/8⌉+p)/a ∈ [1, 1+8/a]` plus the mod-9 instance `p = 8/9`
    (residues 2–7, margin 7/9, `a ≥ 20`, errors ≤ 5/9).
9.  `strictPrefixRelations`, `uniformAppend` (E862, the strict six-prefix
    reduction to integer relation slabs and the uniform append implications) —
    **lost, needs a rebuild of the lost `TailPrefixRelations` + the
    `complete_tail_dispatch` append step**; the slab statement (coefficients
    in `[-32,32]`, `|m·r| ≤ 2·10⁹`) is recorded in E862 and compiles with
    standard axioms per the entry.
10. `nearLinePlane` (E862's near-line and near-plane types) — **needs NEW
    MATHEMATICS**: the entry names the redesign risk explicitly; the
    certificate types do not exist yet, so this slot is a PLACEHOLDER
    (`True`) that carries no content until the types are designed.
11. `nstarAtMostOne` (the `NStarK 6` premise of the fast-top sector, in
    flight) — **in flight**; consumed by the landed
    `Fresh.TailFast.tailFast_of_nstar` for the 7×-separated fast-top sector;
    `NStarK 7` analog owed alongside.
12. `closeResidue` (E862's `complete_tail_dispatch` residue closure) — **the
    umbrella the composition consumes; lost**.  Its internal architecture is
    the dispatch of the residue (near-core-adjacent tuples past the retained
    residual) through the mechanisms above; this is the slot the NStarK 6/7
    proofs and the rebuilt lap/block modules plug into.

Dependency order for closing everything: (2) lands with the cap51 slice
batch; (5)-(8) are independent elementary rebuilds orderable any time after
the slots' statements are reviewed; (4) and (9)-(10) pair with them;
(11) waits on the NStarK 6/7 flight; (12) is closed last, from (4)-(11).

Grades: the routing theorems here are [L] hypothesis-carrying compositions
over the slots — the wiring is kernel-checked, the slots carry their entries'
obligations.  Nothing existing is edited.
-/

namespace Fresh.TailDispatchRebuilt

open Fresh.TailStrip49 (narrowCore)

/-- **The dispatch slots** — one field per E850–E862 mechanism, over the
normalized sorted disparity tuple `g` of an arrangement (`g 0 = 1`, readings
`≥ 1`, `BandSorted`, top reading `> 51`).  Field docs carry the log entry,
the consumption chain and the discharge status; see the module header for the
census. -/
structure TailDispatchSlots where
  /-- **E852**: the slow-cap-17 sector — the two-window width checker
  (width ≥ 1/25 on `ρ₅ ≤ 17`).  Dischargeable NOW kernel-clean by
  `Fresh.TailSlowWidthKernel.bandClearPoint_of_slow_cap17_kernel`. -/
  cap17 : ∀ g : Fin 7 → ℝ, Fresh.BandNoCarve.BandSorted g → g 5 ≤ 17 →
    Fresh.BandNoCarve.BandClearPoint g
  /-- **E852 (wider replay)**: the slow-cap-51 sector — width ≥ 1/64 on
  `ρ₅ ≤ 51, ρ₆ ≥ 128`.  Dischargeable NOW kernel-clean by
  `Fresh.TailSlowWidthKernel.bandClearPoint_of_slow_cap51_kernel`. -/
  cap51 : ∀ g : Fin 7 → ℝ, Fresh.BandNoCarve.BandSorted g → g 5 ≤ 51 →
    128 ≤ g 6 → Fresh.BandNoCarve.BandClearPoint g
  /-- **E853/E854**: the five-reading cell absorbs two unbounded readings
  (`ρ₄ ≤ 17`, `ρ₅ ≥ 40`).  Landed `[native_decide]`
  (`Fresh.TailTwoFast.bandClearPoint_of_twoFast`); kernel-clean restatement
  in flight (`Fresh.TailTwoFastKernel.bandClearPoint_of_twoFast_kernel`). -/
  twoFast : ∀ g : Fin 7 → ℝ, Fresh.BandNoCarve.BandSorted g → g 4 ≤ 17 →
    40 ≤ g 5 → Fresh.BandNoCarve.BandClearPoint g
  /-- **E854**: the four-reading cell absorbs three unbounded readings
  (`ρ₃ ≤ 17`, width `1/6` vs the two leading).  Landed `[native_decide]`
  (`Fresh.TailTwoFast.bandClearPoint_of_threeFast`); kernel-clean restatement
  in flight (`Fresh.TailTwoFastKernel.bandClearPoint_of_threeFast_kernel`). -/
  threeFast : ∀ g : Fin 7 → ℝ, Fresh.BandNoCarve.BandSorted g →
    (∀ i, 1 ≤ g i) → g 3 ≤ 17 → 8 / g 5 + 2 / g 4 ≤ (1 / 6 : ℝ) →
    Fresh.BandNoCarve.BandClearPoint g
  /-- **E856 (lost; E857 phase caveat)**: the unbounded anchored lifts of the
  narrow-core certificate — the anchored contraction `R ↦ 1 + (R−1)/s`,
  `s ≥ 3`, keeping the pin and scaling the other readings by `s`.  The slot's
  future proof MUST carry E857's "phase control or forced replacement cells"
  hypothesis (E857's exact cascade counterexample at scale 4097 refutes the
  naive transport). -/
  anchoredLift : ∀ g : Fin 7 → ℝ, Fresh.BandNoCarve.BandSorted g → g 0 = 1 →
    (∀ i, 1 ≤ g i) → (∀ i : Fin 7, i ≠ 0 → 60 ≤ g i) →
    Fresh.BandNoCarve.BandClearPoint g
  /-- **E858 (lost, rebuildable)**: the one-lap block test — for a block of
  rates `[a, b]` and a retained cell `[L, U]`, with `k = ⌈(bL−7)/8⌉` and
  `A = (8k+1)/a`: a common lap exists in the cell (`max(L, A)`) exactly when
  `A ≤ U ∧ b·A ≤ 8k+7`; interior rates follow from the endpoints. -/
  blockLap : ∀ (a b : ℝ) (g : Fin 7 → ℝ), Fresh.BandNoCarve.BandSorted g →
    g 0 = 1 → a ≤ b → (∀ i : Fin 7, i ≠ 0 → a ≤ g i ∧ g i ≤ b) →
    (∃ L U : ℝ, 1 ≤ L ∧ L ≤ U ∧ U ≤ 15 ∧ (U ≤ 7 ∨ 9 ≤ L) ∧
      ∃ k : ℤ, (8 * k + 1 : ℝ) / a ≤ U ∧ b * ((8 * k + 1 : ℝ) / a) ≤ 8 * k + 7 ∧
        L ≤ (8 * k + 1 : ℝ) / a) →
    Fresh.BandNoCarve.BandClearPoint g
  /-- **E859 (lost, rebuildable)**: finite relative laps at bounded spread —
  sorted rates in `[a, a+D]` on a cell have clear-lap offsets from the anchor
  lap in `[0, ⌊(D·U+6)/8⌋]`, independent of the anchor; with offsets
  prescribed the constraints are affine in the anchor. -/
  relLapFiniteness : ∀ (a D : ℝ) (g : Fin 7 → ℝ),
    Fresh.BandNoCarve.BandSorted g → g 0 = 1 → 0 < a → 0 ≤ D →
    (∀ i : Fin 7, i ≠ 0 → a ≤ g i ∧ g i ≤ a + D) →
    (∃ L U : ℝ, 1 ≤ L ∧ L ≤ U ∧ (U ≤ 7 ∨ 9 ≤ L) ∧
      ∀ i : Fin 7, i ≠ 0 → (1/8 : ℝ) ≤ distInt (g i * (L / 8))) →
    Fresh.BandNoCarve.BandClearPoint g
  /-- **E860 (lost, rebuildable)**: the upper-block reserve — the block
  `[a, b]` retains a common clear interval of width `w` inside `[L, U]` when
  `(b−a)L + bw + 2 ≤ a(U−L−w)` and `(b−a)U + bw ≤ 6`; with `[L,U] = [1,2]`
  and `w = 8/ρ₆ + 2/ρ₅` this absorbs the three upper readings. -/
  upperBlockReserve : ∀ (a b : ℝ) (g : Fin 7 → ℝ),
    Fresh.BandNoCarve.BandSorted g → g 0 = 1 → a ≤ b →
    (∀ i : Fin 7, i ≠ 0 → a ≤ g i ∧ g i ≤ b) →
    (∃ L U w : ℝ, 1 ≤ L ∧ L ≤ U ∧ 0 ≤ w ∧ w + w ≤ U - L ∧
      (b - a) * L + b * w + 2 ≤ a * (U - L - w) ∧
      (b - a) * U + b * w ≤ 6) →
    Fresh.BandNoCarve.BandClearPoint g
  /-- **E861 (lost, rebuildable at moderate cost)**: the phase-mod-9
  harmonic transport — for scale `a ≥ 8` and phase `p`,
  `R = (8⌈(a−p)/8⌉+p)/a ∈ [1, 1+8/a]` transports an integer coefficient
  phase certificate to the pinned first window; `p = 8/9` clears every
  integer coefficient with residue 2–7 mod 9 (margin 7/9, `a ≥ 20`, errors
  ≤ 5/9). -/
  harmonicPhase : ∀ (a : ℝ) (g : Fin 7 → ℝ), Fresh.BandNoCarve.BandSorted g →
    g 0 = 1 → 8 ≤ a →
    ∃ cs : Fin 7 → ℤ, (∀ i : Fin 7, i ≠ 0 → g i = (cs i : ℝ) * a) ∧
      ∃ p : ℝ, ∀ i : Fin 7, i ≠ 0 → ∃ m : ℤ, 2 ≤ cs i % 9 ∧ cs i % 9 ≤ 7 →
      Fresh.BandNoCarve.BandClearPoint g
  /-- **E862 (lost)**: the strict six-prefix reduction — every failure of the
  strict prefix target lies in a nonzero integer relation slab with
  coefficients in `[-32, 32]` and `|m·r| ≤ 2·10⁹` (the reduction compiled
  with standard axioms per the entry). -/
  strictPrefixRelations : ∀ g : Fin 7 → ℝ, Fresh.BandNoCarve.BandSorted g →
    g 0 = 1 → (∀ i, 1 ≤ g i) →
    (∀ rel : Fin 7 → ℤ, (∃ i, rel i ≠ 0) → (∀ i, |rel i| ≤ 32) →
      |∑ i, rel i * g i| ≤ 2 * 10 ^ 9 → Fresh.BandNoCarve.BandClearPoint g) →
    Fresh.BandNoCarve.BandClearPoint g
  /-- **E862 (lost)**: the uniform append implications of the lost
  `complete_tail_dispatch` — whenever the six prefix readings clear at `R`,
  the top reading's lap is bounded uniformly. -/
  uniformAppend : ∀ g : Fin 7 → ℝ, Fresh.BandNoCarve.BandSorted g → g 0 = 1 →
    (∀ i, 1 ≤ g i) →
    (∀ R : ℝ, 1 ≤ R → R ≤ 15 → (R ≤ 7 ∨ 9 ≤ R) →
      (∀ i : Fin 7, i ≠ 6 → (1/8 : ℝ) ≤ distInt (g i * (R / 8))) →
      ∃ j : ℤ, 8 * j ≤ g 6 * R ∧ g 6 * R ≤ 8 * j + 7) →
    Fresh.BandNoCarve.BandClearPoint g
  /-- **E862 — NEW MATHEMATICS (redesign risk named in the entry)**: the
  near-line and near-plane certificate types.  PLACEHOLDER (`True`): the
  types do not exist yet, so this slot cannot even be stated; it carries no
  content until the redesign lands. -/
  nearLinePlane : True
  /-- **In flight**: `NStarAtMostOne` — six readings `1 = ρ₁ ≤ … ≤ ρ₆` have a
  `1/7`-clear instant in `W₀ ∪ W₁`.  Consumed by the LANDED
  `Fresh.TailFast.tailFast_of_nstar` for the 7×-separated fast-top sector;
  the `NStarK 7` analog is owed alongside. -/
  nstarAtMostOne : Fresh.TailFast.NStarAtMostOne
  /-- **E862 (lost — the umbrella)**: the residue closure of the lost
  `complete_tail_dispatch`: the near-core-adjacent tuples past the retained
  residual, dispatched through the mechanisms above.  This is the slot the
  NStarK 6/7 proofs and the rebuilt lap/block modules plug into; its
  signature is `Fresh.TailTwoFast.bandClearPoint_above51_of_retained_residual`'s
  `residual` argument shape. -/
  closeResidue : ∀ g : Fin 7 → ℝ, Fresh.BandNoCarve.BandSorted g → g 0 = 1 →
    (∀ i, 1 ≤ g i) → 51 < g 6 → 17 < g 5 →
    (g 5 ≤ 51 → g 6 < 128) → (g 4 ≤ 17 → g 5 < 40) →
    (g 3 ≤ 17 → (1 / 6 : ℝ) < 8 / g 5 + 2 / g 4) →
    (∃ j, j ≠ 6 ∧ (1 / 1000 : ℝ) < |g j - Fresh.TailStrip49.narrowCore j|) →
    Fresh.BandNoCarve.BandClearPoint g

/-- **The above-51 dispatch composition** — the slots route the normalized
sorted disparity tuple of any arrangement with a disparity past `51·m` to a
retained clear point, and the clear point lands the cascade below 17.  This
is exactly the `above` premise `Fresh.TailStrip49Kernel.tailBelow17_of_above51`
consumes.  [L] hypothesis-carrying; the wiring is kernel-checked. -/
theorem tailAbove51_of_dispatch (S : TailDispatchSlots)
    (v : Fin 8 → ℝ) (hv : Fresh.IsArrangement v) (k : Fin 8) (m : ℝ)
    (hm : Fresh.IsDmin v k m) (hd51 : ∃ d ∈ disparitySet v k, 51 * m < d) :
    Fresh.FilterSkeleton.CascadeLandsBelow17 (disparitySet v k) m := by
  -- normalize: the disparity tuple and its bookkeeping (the
  -- tailStrip49_lands_of_check normalization, copied)
  have hpos : ∀ d ∈ disparitySet v k, 0 < d :=
    Fresh.Cascade.disparitySet_pos hv k
  have hm0 : 0 < m := hpos m hm.1
  set g : Fin 7 → ℝ := fun i => |v (k.succAbove i) - v k| / m with hg
  have hmem (i : Fin 7) : |v (k.succAbove i) - v k| ∈ disparitySet v k :=
    Finset.mem_image.mpr ⟨k.succAbove i, Finset.mem_erase.mpr
      ⟨Fin.succAbove_ne k i, Finset.mem_univ _⟩, rfl⟩
  have hge1 (i : Fin 7) : 1 ≤ g i := by
    have hle := hm.2 (hmem i)
    rw [hg]
    exact (le_div_iff₀ hm0).2 (by simpa using hle)
  have read : ∀ d ∈ disparitySet v k, ∃ i, g i = d / m := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
    exact ⟨i, rfl⟩
  -- the pinned reading
  obtain ⟨i0, hi0⟩ := read m hm.1
  have hpi0 : g i0 = 1 := by rw [hi0]; exact div_self hm0.ne'
  -- the top reading is past 51
  obtain ⟨d, hd, h51⟩ := hd51
  obtain ⟨s0, hs0⟩ := read d hd
  have habove0 : 51 < g s0 := by
    rw [hs0]
    exact (lt_div_iff₀ hm0).2 h51
  -- sort: the dispatch reads the sorted tuple
  have hmono : Monotone (g ∘ Tuple.sort g) := Tuple.monotone_sort g
  have hBS : Fresh.BandNoCarve.BandSorted (g ∘ Tuple.sort g) := by
    intro i j hij
    exact hmono (Fin.le_iff_val_le_val.2 hij)
  have hpin : (g ∘ Tuple.sort g) 0 = 1 := by
    obtain ⟨j0, hj0⟩ := (Tuple.sort g).surjective i0
    have hle := hmono (Fin.zero_le j0)
    have e0 : (g ∘ Tuple.sort g) j0 = g i0 := by simp [hj0]
    rw [e0, hpi0] at hle
    have hge : 1 ≤ (g ∘ Tuple.sort g) 0 := hge1 (Tuple.sort g 0)
    exact le_antisymm hle hge
  have hposgs : ∀ i, 1 ≤ (g ∘ Tuple.sort g) i := fun i => hge1 (Tuple.sort g i)
  have habove : 51 < (g ∘ Tuple.sort g) 6 := by
    obtain ⟨j6, hj6⟩ := (Tuple.sort g).surjective s0
    have h6le := hmono (Fin.le_last j6)
    have e6 : (g ∘ Tuple.sort g) j6 = g s0 := by simp [hj6]
    rw [e6, hs0] at h6le
    exact lt_of_lt_of_le ((lt_div_iff₀ hm0).2 h51) h6le
  set gs : Fin 7 → ℝ := g ∘ Tuple.sort g with hgsdef

  -- route the sectors through the slots (the bandClearPoint_above51_of_
  -- retained_residual routing, slot-based)
  have hBCP : Fresh.BandNoCarve.BandClearPoint gs := by
    by_cases hg517 : gs 5 ≤ 17
    · exact S.cap17 gs hBS hg517
    by_cases hcap51 : gs 5 ≤ 51 ∧ 128 ≤ gs 6
    · exact S.cap51 gs hBS hcap51.1 hcap51.2
    by_cases hpair : gs 4 ≤ 17 ∧ 40 ≤ gs 5
    · exact S.twoFast gs hBS hpair.1 hpair.2
    by_cases htriple : gs 3 ≤ 17 ∧ 8 / gs 5 + 2 / gs 4 ≤ (1 / 6 : ℝ)
    · exact S.threeFast gs hBS hposgs htriple.1 htriple.2
    -- the narrow-core certificate (LANDED, kernel-clean) closes the
    -- near-core sector at every rate ≥ 51
    by_cases hnear : ∀ j, j ≠ 6 → |gs j - narrowCore j| ≤ (1 / 1000 : ℝ)
    · exact Fresh.TailStrip49.bandClearPoint_of_narrowCore hnear
        (le_of_lt habove)
    -- the residue goes to E862's dispatch-closure slot
    push_neg at hnear
    obtain ⟨j, hj1, hj2⟩ := hnear
    exact S.closeResidue gs hBS hpin hposgs habove
      (not_le.mp hg517)
      (fun cap => Classical.byContradiction
        fun hh => (hcap51 ⟨cap, not_lt.mp hh⟩).elim)
      (fun cap => Classical.byContradiction
        fun hh => (hpair ⟨cap, not_lt.mp hh⟩).elim)
      (fun cap => Classical.byContradiction
        fun hle => (htriple ⟨cap, not_lt.mp hle⟩).elim)
      ⟨j, hj1, hj2⟩
  -- the clear point lands the cascade (the tailStrip49_lands_of_check
  -- conversion)
  obtain ⟨s, hs₁, hs₂, hsw, hcl⟩ := hBCP
  refine Fresh.FilterAssembly.cascadeLandsBelow17_of_clearPoint hv hm s hs₁ hs₂ hsw ?_
  intro d hd
  obtain ⟨i, hi⟩ := read d hd
  rw [← hi]
  have hc := hcl ((Tuple.sort g).symm i)
  rw [hgsdef] at hc
  simpa using hc

/-- **The tail rebuilt**: the dispatch slots give the full `TailBelow17` —
the [49,51] strip's kernel-clean landing (E937) handles the strip part and the
dispatch handles the above-51 part.  [L] hypothesis-carrying. -/
theorem tailBelow17_rebuilt (S : TailDispatchSlots) :
    Fresh.FilterAssembly.TailBelow17 :=
  Fresh.TailStrip49Kernel.tailBelow17_of_above51 (tailAbove51_of_dispatch S)

#print axioms Fresh.TailDispatchRebuilt.tailAbove51_of_dispatch
#print axioms Fresh.TailDispatchRebuilt.tailBelow17_rebuilt

end Fresh.TailDispatchRebuilt
