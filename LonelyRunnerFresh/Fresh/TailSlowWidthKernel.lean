import Fresh.TailWidthCert
import Fresh.TailW.cap17.Slice01
import Fresh.TailW.cap17.Slice02
import Fresh.TailW.cap17.Slice03
import Fresh.TailW.cap17.Slice04
import Fresh.TailW.cap17.Slice05
import Fresh.TailW.cap17.Slice06
import Fresh.TailW.cap17.Slice07
import Fresh.TailW.cap17.Slice08
import Fresh.TailW.cap17.Slice09
import Fresh.TailW.cap17.Slice10
import Fresh.TailW.cap17.Slice11
import Fresh.TailW.cap17.Slice12
import Fresh.TailW.cap17.Slice13
import Fresh.TailW.cap17.Slice14
import Fresh.TailW.cap17.Slice15
import Fresh.TailW.cap17.Slice16
import Fresh.TailW.cap17.Slice17
import Fresh.TailW.cap17.Slice18
import Fresh.TailW.cap17.Slice19
import Fresh.TailW.cap17.Slice20
import Fresh.TailW.cap17.Slice21
import Fresh.TailW.cap17.Slice22
import Fresh.TailW.cap17.Slice23
import Fresh.TailW.cap17.Slice24
import Fresh.TailW.cap17.Slice25
import Fresh.TailW.cap17.Slice26
import Fresh.TailW.cap51.Slice01
import Fresh.TailW.cap51.Slice02
import Fresh.TailW.cap51.Slice03
import Fresh.TailW.cap51.Slice04
import Fresh.TailW.cap51.Slice05
import Fresh.TailW.cap51.Slice06
import Fresh.TailW.cap51.Slice07
import Fresh.TailW.cap51.Slice08
import Fresh.TailW.cap51.Slice09
import Fresh.TailW.cap51.Slice10
import Fresh.TailW.cap51.Slice11
import Fresh.TailW.cap51.Slice12
import Fresh.TailW.cap51.Slice13
import Fresh.TailW.cap51.Slice14
import Fresh.TailW.cap51.Slice15
import Fresh.TailW.cap51.Slice16
import Fresh.TailW.cap51.Slice17
import Fresh.TailW.cap51.Slice18
import Fresh.TailW.cap51.Slice19
import Fresh.TailW.cap51.Slice20
import Fresh.TailW.cap51.Slice21
import Fresh.TailW.cap51.Slice22
import Fresh.TailW.cap51.Slice23
import Fresh.TailW.cap51.Slice24
import Fresh.TailW.cap51.Slice25
import Fresh.TailW.cap51.Slice26

/-!
# The two slow-cap width checks without the compiler-trust pathway (E984)

Written 2026-11-28.  New file; nothing existing is edited.  The four width checks of
E927 (`TailSlowWidth.lean` and `TailTwoFast.lean`) rest on `checkFirstWith` searches
proved by `native_decide`; this file replaces the two checks `TailSlowWidth.lean`
consumes (`smallSlowWidthCheck`, `cappedWidthCover 17 25`; `slowCap51WidthCheck`,
`cappedWidthCover 51 64`) by the kernel-checked certificates of `Fresh.TailWidthCert`
(slices `Fresh.TailW.cap17` and `Fresh.TailW.cap51`), and restates the theorems
`bandClearPoint_of_slow_cap17`, `bandClearPoint_of_slow_cap51` and
`bandClearPoint_above51_of_large_slow` over them; the proofs are those, copied.

Grades: [L; PROVISIONAL: covering], as for the originals: the root boxes cover the
strip (`roots_cover`) and each leaf's cell is wide and slow-clear.  The claim supported
is the covering step of the tail route, as before.
-/

namespace Fresh.TailSlowWidthKernel

open Fresh Fresh.TailStrip49 Fresh.TailStrip49Cert
open Fresh.TailWidthCert Fresh.TailWidthCert.TailW.cap17 Fresh.TailWidthCert.TailW.cap51

theorem allSlicesCap17 :
    ∀ a, 1 ≤ a → a ≤ 26 → ∀ t ∈ rootTuples a, WidthOK 0 17 25 (rootOf t) := by
  intro a h1 h2
  interval_cases a
  exacts [cap17_slice01, cap17_slice02, cap17_slice03, cap17_slice04, cap17_slice05,
    cap17_slice06, cap17_slice07, cap17_slice08, cap17_slice09, cap17_slice10,
    cap17_slice11, cap17_slice12, cap17_slice13, cap17_slice14, cap17_slice15,
    cap17_slice16, cap17_slice17, cap17_slice18, cap17_slice19, cap17_slice20,
    cap17_slice21, cap17_slice22, cap17_slice23, cap17_slice24, cap17_slice25,
    cap17_slice26]

theorem allSlicesCap51 :
    ∀ a, 1 ≤ a → a ≤ 26 → ∀ t ∈ rootTuples a, WidthOK 0 51 64 (rootOf t) := by
  intro a h1 h2
  interval_cases a
  exacts [cap51_slice01, cap51_slice02, cap51_slice03, cap51_slice04, cap51_slice05,
    cap51_slice06, cap51_slice07, cap51_slice08, cap51_slice09, cap51_slice10,
    cap51_slice11, cap51_slice12, cap51_slice13, cap51_slice14, cap51_slice15,
    cap51_slice16, cap51_slice17, cap51_slice18, cap51_slice19, cap51_slice20,
    cap51_slice21, cap51_slice22, cap51_slice23, cap51_slice24, cap51_slice25,
    cap51_slice26]

/-- [L; PROVISIONAL: covering] `TailSlowWidth.bandClearPoint_of_slow_cap17` without the
compiler-trust pathway: slow cap 17 suffices for every fastest rate at or above 50. -/
theorem bandClearPoint_of_slow_cap17_kernel {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (hslow : g 5 ≤ 17) (hfast : 50 ≤ g 6) :
    Fresh.BandNoCarve.BandClearPoint g := by
  obtain ⟨L, U, hW, hwid, hcl⟩ := widthCells_of_slices (by decide) (by decide)
    (by decide) allSlicesCap17 g pin ordered (fun i hi => Nat.not_lt_zero _ hi) hslow
  exact bandClearPoint_of_retained_cell (by decide) hW hwid hcl
    (by exact_mod_cast hfast)

/-- [L; PROVISIONAL: covering] `TailSlowWidth.bandClearPoint_of_slow_cap51` without the
compiler-trust pathway: with the second-fastest reading capped at 51, the last reading
can be absorbed at every rate at or above 128. -/
theorem bandClearPoint_of_slow_cap51_kernel {g : Fin 7 → ℝ}
    (pin : g 0 = 1) (ordered : Monotone g) (hslow : g 5 ≤ 51) (hfast : 128 ≤ g 6) :
    Fresh.BandNoCarve.BandClearPoint g := by
  obtain ⟨L, U, hW, hwid, hcl⟩ := widthCells_of_slices (by decide) (by decide)
    (by decide) allSlicesCap51 g pin ordered (fun i hi => Nat.not_lt_zero _ hi) hslow
  exact bandClearPoint_of_retained_cell (by decide) hW hwid hcl
    (by exact_mod_cast hfast)

/-- [L; PROVISIONAL: covering] `TailSlowWidth.bandClearPoint_above51_of_large_slow`
without the compiler-trust pathway: above 51, only tuples with a second-fastest reading
above 17 still require a separate landing argument. -/
theorem bandClearPoint_above51_of_large_slow_kernel
    (largeSlow : ∀ g : Fin 7 → ℝ, g 0 = 1 → Monotone g → 51 < g 6 → 17 < g 5 →
      Fresh.BandNoCarve.BandClearPoint g)
    {g : Fin 7 → ℝ} (pin : g 0 = 1) (ordered : Monotone g) (fast : 51 < g 6) :
    Fresh.BandNoCarve.BandClearPoint g := by
  by_cases small : g 5 ≤ 17
  · exact bandClearPoint_of_slow_cap17_kernel pin ordered small (by linarith)
  · exact largeSlow g pin ordered fast (lt_of_not_ge small)

#print axioms allSlicesCap17
#print axioms allSlicesCap51
#print axioms bandClearPoint_of_slow_cap17_kernel
#print axioms bandClearPoint_of_slow_cap51_kernel
#print axioms bandClearPoint_above51_of_large_slow_kernel

end Fresh.TailSlowWidthKernel
