# Landing continuity (order eight): producer report v1

2026-12-12. Brief C (`brief_lsc.md`). Producer output only: it has not been through the lead's serial check or the
independent reviewer, and no acceptance is claimed.

## Frame contract (brief)

- Entry: present (`LonelyAt`, `sep_eq`, `LandsBy`, `landsBy_of_lonelyAt`, `lonely_nbhd_of_strict`, `circDist`,
  `circDist_lipschitz`, `lonelyAt_of_close`).
- Derivation: present (note `docs/n8/lower/DYADIC_ORDER8_NBHD_v2.md` §7, items 1-3).
- Paid reuse / consumer connection: the reuse is named. The only named consumer is the note's §9 open item "A Lean form
  of §7". No ledger task consumes this module. `ESTABLISHED.md` §2 (PAID) was grepped for continuity, semicontinuity,
  `LandsBy`, `lonely_nbhd` and `lonelyAt_of_close`, with no match, so this is not a reproof of a paid module.
- Unproved premises / exceptions: given in the brief (the converse is not proved). See the complement below.

Reuse as actually used: `Arrangement.LonelyAt`, `Arrangement.sep`, `Arrangement.sep_eq`, `Arrangement.circDist_abs_mul`,
`circDist_continuous`, `circDist_eq_infDist`, `LRC.SpecN.DyadicCap.LandsBy`, `LRC.SpecN.DyadicCap.landsBy_of_lonelyAt`.
`lonely_nbhd_of_strict` and `lonelyAt_of_close` were not needed: the open-condition step is done directly from
`circDist_continuous`, which is the same argument, and `circDist_lipschitz` was not used.

## Artefact

- `/Users/trentpalelei/Math Ex/LonelyRunner/LonelyRunner/LRC/Spec/LandingContinuityN.lean`: a new file, 296 lines,
  SHA-256 `599f4f967b738b4a01b9d64bc00fc0b1b131c9ad26aaf31882c6163957b88de7`. Namespace
  `LRC.SpecN.LandingContinuity`. It imports `LonelyRunner.LRC.Spec.DyadicCapN` and nothing else.
- No existing file was edited and nothing was committed. The nested repo HEAD at the time of the check was
  `6ff0679b31f9d0618174a1ecbece36791e84d25c`.

## Statements (verbatim)

```lean
def IsFirstLonely (v : Fin 8 → ℝ) (k : Fin 8) (x : ℝ) : Prop :=
  0 < x ∧ LonelyAt v k x ∧ ∀ s : ℝ, 0 < s → LonelyAt v k s → x ≤ s

theorem isFirstLonely_unique {v : Fin 8 → ℝ} {k : Fin 8} {x y : ℝ}
    (hx : IsFirstLonely v k x) (hy : IsFirstLonely v k y) : x = y

theorem landsBy_isFirstLonely {v : Fin 8 → ℝ} {k : Fin 8} {θ : ℝ} (h : LandsBy v k θ) :
    ∃ N : ℕ, move 8 (diffSet v k) ((move 8 (diffSet v k))^[N] (firstReading v k))
        = (move 8 (diffSet v k))^[N] (firstReading v k) ∧
      IsFirstLonely v k ((move 8 (diffSet v k))^[N] (firstReading v k)) ∧
      (move 8 (diffSet v k))^[N] (firstReading v k) ≤ θ

theorem circDist_le_abs_sub_int (x : ℝ) (m : ℤ) : circDist x ≤ |x - m|

theorem circDist_le_abs (x : ℝ) : circDist x ≤ |x|

theorem blocked_early {v' : Fin 8 → ℝ} {k i : Fin 8} {D t : ℝ} (hD : |v' i - v' k| < D)
    (ht : 0 < t) (htD : t ≤ 1 / (8 * D)) : circDist (sep v' k i t) < (8 : ℝ)⁻¹

theorem not_lonely_nbhd {v : Fin 8 → ℝ} {k : Fin 8} {T : ℝ}
    (h : ∀ t ∈ Ioc 0 T, ¬ LonelyAt v k t) :
    ∀ᶠ v' in 𝓝 v, ∀ t ∈ Ioc 0 T, ¬ LonelyAt v' k t

theorem landing_mem_of_strict {v : Fin 8 → ℝ} {k : Fin 8} {a t₀ : ℝ}
    (hno : ∀ s ∈ Ioc 0 a, ¬ LonelyAt v k s) (ht₀ : 0 < t₀)
    (hclear : ∀ i : Fin 8, i ≠ k → (8 : ℝ)⁻¹ < circDist (sep v k i t₀)) :
    ∀ᶠ v' in 𝓝 v, Function.Injective v' →
      LandsBy v' k t₀ ∧
      ∃ N : ℕ, move 8 (diffSet v' k) ((move 8 (diffSet v' k))^[N] (firstReading v' k))
          = (move 8 (diffSet v' k))^[N] (firstReading v' k) ∧
        IsFirstLonely v' k ((move 8 (diffSet v' k))^[N] (firstReading v' k)) ∧
        a < (move 8 (diffSet v' k))^[N] (firstReading v' k) ∧
        (move 8 (diffSet v' k))^[N] (firstReading v' k) ≤ t₀

theorem landing_continuous {v : Fin 8 → ℝ} {k : Fin 8} {L ε t₀ : ℝ}
    (hL : IsFirstLonely v k L) (hε : 0 < ε) (ht₀ : t₀ ∈ Ioo L (L + ε))
    (hclear : ∀ i : Fin 8, i ≠ k → (8 : ℝ)⁻¹ < circDist (sep v k i t₀)) :
    ∀ᶠ v' in 𝓝 v, Function.Injective v' →
      LandsBy v' k t₀ ∧ (∃ x : ℝ, IsFirstLonely v' k x) ∧
      ∀ x : ℝ, IsFirstLonely v' k x → x ∈ Ioo (L - ε) (L + ε)

theorem strict_of_interior {v : Fin 8 → ℝ} {k : Fin 8} {L R t : ℝ}
    (hlon : ∀ s ∈ Icc L R, LonelyAt v k s) (ht : t ∈ Ioo L R) :
    ∀ i : Fin 8, i ≠ k → (8 : ℝ)⁻¹ < circDist (sep v k i t)

theorem landing_continuous_of_width {v : Fin 8 → ℝ} {k : Fin 8} {L R ε : ℝ}
    (hL : IsFirstLonely v k L) (hLR : L < R) (hlon : ∀ s ∈ Icc L R, LonelyAt v k s)
    (hε : 0 < ε) :
    ∀ᶠ v' in 𝓝 v, Function.Injective v' →
      LandsBy v' k (L + min ε (R - L) / 2) ∧ (∃ x : ℝ, IsFirstLonely v' k x) ∧
      ∀ x : ℝ, IsFirstLonely v' k x → x ∈ Ioo (L - ε) (L + ε)
```

## What is proved (checked Lean result, at the scope stated)

- **Item 1, `not_lonely_nbhd`.** This needs no hypothesis on `v`. The brief's premise `v i ≠ v k` is not needed: for any
  `i ≠ k`, with `D = |v i − v k| + 1`, the reading `i` is in the way for `0 < t ≤ 1/(8D)` for every `v'` with
  `|v' i − v' k| < D` (`blocked_early`, via `circDist x ≤ |x|`). On `Icc (1/(8D)) T`, "some reading `< 1/8`" is open in
  `(v', t)`, and the tube lemma `IsCompact.eventually_forall_of_forall_eventually` gives the neighbourhood.
- **Item 2.** The landing is stated both ways.
  - Through `LandsBy`: `landing_mem_of_strict` names the cascade's fixed point `iterate N (firstReading v' k)`. It is a
    move fixed point, an `IsFirstLonely` instant, and lies in `(a, t₀]`.
  - With an explicit first-lonely-instant predicate: `IsFirstLonely`, used in `landing_continuous`.
  - `landsBy_isFirstLonely` and `isFirstLonely_unique` show that the two coincide whenever `LandsBy` holds.
  - `landing_continuous` is the brief's item 2. It needs no injectivity of `v` (only `v'` must be injective, for
    `landsBy_of_lonelyAt`). `LonelyAt v k L` enters only through `IsFirstLonely`.
- **Item 3, `strict_of_interior`.** This also needs no injectivity: a zero reading has `circDist 0 = 0 < 1/8`, which
  loneliness on `[L, R]` excludes. The reading at exactly `1/8` is reduced through `circDist_abs_mul` to `|d| > 0`, then
  split on `fract = 1/8` (in the way at `t − η`) or `fract = 7/8` (in the way at `t + η`), with
  `η = min((t−L)/2, (R−t)/2, 1/(16|d|))`.
- **Items 2 and 3 together, `landing_continuous_of_width`.** If the landing lies in a lonely component of positive width,
  then for every `ε > 0` the landing of every injective `v'` near `v` lies in `(L − ε, L + ε)`.

## Explicit complement (not proved here)

- Where the landing of `v` is, and whether `v` has one at all: existence is a hypothesis (`IsFirstLonely v k L`, or a
  strictly clear `t₀`).
- The isolated case (`R = L`, with no strictly clear instant just after `L`): the converse "isolated ⇒ discontinuous" of
  note §7 is not proved. Nothing is proved about where a nearby landing falls in that case (note §9, last item).
- No explicit radius: all neighbourhoods are `∀ᶠ v' in 𝓝 v` in the product topology on `Fin 8 → ℝ`.
- Non-injective `v'`: excluded in items 2 and 3. Item 1 covers all `v'`.
- Nothing about the cascade's intermediate iterates beyond what `LandsBy` already carries.
- Nothing about the three point-only reading sets of note §8 R10-1. For them no strictly clear instant exists in
  `(0, 1]`, so items 2 and 3 do not apply.

## Commands, environment and output (verbatim)

Environment: macOS (Darwin 27.2.0), `lean-toolchain` = `leanprover/lean4:v4.29.1`. Both commands were run in
`/Users/trentpalelei/Math Ex/LonelyRunner`.

`lake env lean LonelyRunner/LRC/Spec/LandingContinuityN.lean` exited 0. Its complete output (the stderr and stdout
together contain no warnings and no errors) was:

```
'LRC.SpecN.LandingContinuity.isFirstLonely_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.LandingContinuity.landsBy_isFirstLonely' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.LandingContinuity.circDist_le_abs_sub_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.LandingContinuity.circDist_le_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.LandingContinuity.blocked_early' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.LandingContinuity.not_lonely_nbhd' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.LandingContinuity.landing_mem_of_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.LandingContinuity.landing_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.LandingContinuity.strict_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.LandingContinuity.landing_continuous_of_width' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake build LonelyRunner.LRC.Spec.LandingContinuityN` exited 0. Its final line was:

```
Build completed successfully (2558 jobs).
```

The build log also shows a replayed long-line linter warning from the existing file `LRC/Spec/DyadicCapN.lean:37`. That
file was not edited. The build reports no warning for the new module.

Source scan: `grep -n -E "sorry|admit|native_decide|axiom |unsafe"` finds one hit, line 48, which is the docstring
sentence "No `sorry`, no `admit`, no `native_decide`, no new axioms." The scan finds no `sorry`, `admit`,
`native_decide`, `axiom` declarations or `unsafe` code.

## Unfinished

Nothing in items 1-3 is unfinished. The optional converse (isolated ⇒ discontinuous) was not attempted.
