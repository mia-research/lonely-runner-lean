# Dyadic families: cascade cap and explicit radius (Order 8) — producer report v1

2026-12-12.  Producer: Claude Code subagent, Brief B (`brief_lean.md`).  **Not accepted**: awaits the lead's serial compiler check and the independent reviewer.  Not committed.

## Frame contract (brief check)

- Entry and hypotheses: present (DyadicScaleN / DyadicNbhdN / DyadicSubjectN / Doors / Iteration / Arrangement, by name).
- Forced move to derive: present (cap on the cascade's fixed point; explicit radius).
- Paid reuse: the entry modules are **not** in `ESTABLISHED.md` §2 PAID (ledger generated 2026-12-06; the dyadic modules are dated 2026-12-12).  They were reused by exact name as existing compiled Lean, not as paid scopes.  `LRC.Deformation.lonelyAt_of_close` (`Spec/DeformationN.lean`) and `circDist_lipschitz` (`LRC/Defs.lean`) were also reused; neither is a PAID ledger entry.
- **Consumer connection: not named in the brief.**  No consumer of `LandsBy` or of the radius is identified; this report does not invent one.
- Unproved premises: the brief labelled the radius derivation `[P]`; it is now a checked Lean result (below), with one correction (section "Derivation check").

## Files (new; no existing file edited)

- `LonelyRunner/LonelyRunner/LRC/Spec/DyadicCapN.lean`  sha256 `04f4737fdc1e914a08d4702e6ed8d351941edefc4b9b61e6bb67b8d4a000a47b`
- `LonelyRunner/LonelyRunner/LRC/Spec/DyadicRadiusN.lean`  sha256 `f181b1300541e17cec607dfe70ddef7046268151bdca29c1574c702b46cc5967`
- Build log: `experiments/n8/lower/dyadic_cap_radius_build_v1.out`
- `lake env lean` stdout/stderr: `experiments/n8/lower/DyadicCapN_lean_v1.{out,err}`, `experiments/n8/lower/DyadicRadiusN_lean_v1.{out,err}`

## Environment and commands

Lean (version 4.29.1, arm64-apple-darwin24.6.0, commit f72c35b3f637c8c6571d353742168ab66cc22c00, Release); toolchain `leanprover/lean4:v4.29.1`; project `/Users/trentpalelei/Math Ex/LonelyRunner`.

```
cd "/Users/trentpalelei/Math Ex/LonelyRunner"
lake build LonelyRunner.LRC.Spec.DyadicCapN LonelyRunner.LRC.Spec.DyadicRadiusN   # exit 0
lake env lean LonelyRunner/LRC/Spec/DyadicCapN.lean      # exit 0, stderr empty (0 bytes)
lake env lean LonelyRunner/LRC/Spec/DyadicRadiusN.lean   # exit 0, stderr empty (0 bytes)
```

Build final line: `Build completed successfully (2559 jobs).`
Warnings in the two new files: style linter only (`linter.style.longLine`, docstring lines over 100 characters: DyadicCapN lines 12, 20, 21, 28, 31, 35, 36, 37; DyadicRadiusN line 19).  No other warnings in the new files.
Scan of both files for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`: only hits are the docstring sentence "No `sorry`, no `native_decide`, no new axioms."

## `#print axioms` (verbatim, `lake env lean` stdout)

```
'LRC.SpecN.DyadicCap.firstReading_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.landsBy_of_lonelyAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.doorCapped_of_landsBy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.doorArrives_of_landsBy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.lonelyAt_of_clr' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.four_high_clr_subject' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.layered_clr_subject' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.four_high_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.layered_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.nbhd_lonelyAt_of_strict_readings' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.nbhd_landsBy_of_clr' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.four_high_nbhd_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicCap.layered_nbhd_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicRadius.clr_emod' depends on axioms: [propext]
'LRC.SpecN.DyadicRadius.odd_emod' depends on axioms: [propext, Quot.sound]
'LRC.SpecN.DyadicRadius.reduce_numerator' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicRadius.residue_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicRadius.margin_of_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicRadius.margin_at_instant' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicRadius.lonelyAt_of_radius_clr' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicRadius.radius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicRadius.radius_of_clr' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicRadius.reduce_subject' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicRadius.four_high_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
'LRC.SpecN.DyadicRadius.layered_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## The connecting objects (Task 1)

For subject `k` of `v`: difference set `diffSet v k` (the seven `|v i − v k|`), `m = leastDisp v k` (`leastDisp_mem`), `n = 8`, start `firstReading v k`, which `firstReading_eq` shows equals `1 / (((8 : ℕ) : ℝ) * leastDisp v k)`, the start `1 / (n * m)` of `first_isolation_of_fixed`.  `lonelyAt_iff_lonely_diffSet` converts `LonelyAt v k` to `Lonely 8 (diffSet v k)`.  The chain used: `bound_le_of_lonely` (start ≤ θ), `iterate_le_of_lonely` (every iterate ≤ θ), `exists_fixed_of_lonely` (some iterate fixed), `first_isolation_of_fixed` (the fixed iterate is lonely and at or before every positive lonely instant).  No new connecting lemma was needed beyond `firstReading_eq`.

## Derivation check (Task 2)

The brief's derivation holds, with one correction to a phrase: moving every speed by at most `δ` moves each reading by at most `2δ`, and its phase at `θ' = u/(2^(e+3) c)` by at most `2δ θ' = 2δ u/(2^(e+3) c)`, not `2δ/c` in general.  The bound `2δ/c` holds **because** `u < 2^(e+3)` (the reduction of `u` mod `2^(e+3)`, `reduce_numerator`); with `δ = c/2^(e+4)`, `2δ/c = 1/2^(e+3)`, which equals the margin.  The exact condition is `2δ θ' ≤ 1/2^(e+3)`, i.e. `δ ≤ c/(2u)`; Lean proves this sharper `u`-dependent radius and derives `c/2^(e+4)` from it.  The radius is a **closed** box (`≤`), not only the open one.  Margin: residue `r = uK mod 2^(e+3)` is an integer with `2^e < r < 7·2^e` (`residue_strict`), hence `2^e + 1 ≤ r ≤ 7·2^e − 1` and `circDist ≥ 1/8 + 1/2^(e+3)` (`margin_of_strict`).

## Statements (verbatim from source; namespaces `LRC.SpecN.DyadicCap`, `LRC.SpecN.DyadicRadius`)

```lean
def LandsBy (v : Fin 8 → ℝ) (k : Fin 8) (θ : ℝ) : Prop :=
  (∀ N : ℕ, (move 8 (diffSet v k))^[N] (firstReading v k) ≤ θ) ∧
  ∃ N : ℕ, move 8 (diffSet v k) ((move 8 (diffSet v k))^[N] (firstReading v k))
      = (move 8 (diffSet v k))^[N] (firstReading v k) ∧
    0 < (move 8 (diffSet v k))^[N] (firstReading v k) ∧
    LonelyAt v k ((move 8 (diffSet v k))^[N] (firstReading v k)) ∧
    (move 8 (diffSet v k))^[N] (firstReading v k) ≤ θ ∧
    ∀ s : ℝ, 0 < s → LonelyAt v k s → (move 8 (diffSet v k))^[N] (firstReading v k) ≤ s

=== DyadicCapN.lean

theorem firstReading_eq (v : Fin 8 → ℝ) (k : Fin 8) :
    firstReading v k = 1 / (((8 : ℕ) : ℝ) * leastDisp v k)

theorem landsBy_of_lonelyAt {v : Fin 8 → ℝ} (hv : Function.Injective v) (k : Fin 8) {θ : ℝ}
    (hθ : 0 < θ) (hl : LonelyAt v k θ) : LandsBy v k θ

theorem doorCapped_of_landsBy {v : Fin 8 → ℝ} {k : Fin 8} {θ : ℝ} (h : LandsBy v k θ) :
    DoorCapped v k

theorem doorArrives_of_landsBy {v : Fin 8 → ℝ} {k : Fin 8} {θ : ℝ} (h : LandsBy v k θ) :
    DoorArrives v k

theorem lonelyAt_of_clr (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ) (u : ℤ)
    (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u) :
    LonelyAt v k ((u : ℝ) / (2 ^ (e + 3) * c))

theorem four_high_clr_subject (w : Fin 8 → ℤ) (hw : Function.Injective w) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ ∀ i, i ≠ k → Clr e (w i - w k) u

theorem layered_clr_subject (w : Fin 8 → ℤ) (hw : Function.Injective w) (k : Fin 8) (e m : ℕ)
    (cut : ℕ → ℕ) (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ ∀ i, i ≠ k → Clr e (w i - w k) u

theorem four_high_cap (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ (∀ i, i ≠ k → Clr e (w i - w k) u) ∧
      LandsBy v k ((u : ℝ) / (2 ^ (e + 3) * c))

theorem layered_cap (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e m : ℕ) (cut : ℕ → ℕ)
    (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ (∀ i, i ≠ k → Clr e (w i - w k) u) ∧
      LandsBy v k ((u : ℝ) / (2 ^ (e + 3) * c))

theorem nbhd_lonelyAt_of_strict_readings (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (θ : ℝ)
    (hs : ∀ i, i ≠ k → (8 : ℝ)⁻¹ < circDist (((w i - w k : ℤ) : ℝ) * θ)) :
    ∀ᶠ v' in 𝓝 v, LonelyAt v' k (θ / c)

theorem nbhd_landsBy_of_clr (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ) (u : ℤ) (hu : Odd u) (hu0 : 0 < u)
    (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∀ᶠ v' in 𝓝 v, Function.Injective v' → LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c))

theorem four_high_nbhd_cap (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧
      ∀ᶠ v' in 𝓝 v, Function.Injective v' → LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c))

theorem layered_nbhd_cap (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e m : ℕ) (cut : ℕ → ℕ)
    (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧
      ∀ᶠ v' in 𝓝 v, Function.Injective v' → LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c))

=== DyadicRadiusN.lean
theorem clr_emod (k : ℕ) (K u : ℤ) : Clr k K (u % 2 ^ (k + 3)) ↔ Clr k K u

theorem odd_emod (k : ℕ) {u : ℤ} (hu : Odd u) : Odd (u % 2 ^ (k + 3))

theorem reduce_numerator {ι : Type*} (K : ι → ℤ) (k : ℕ) {u : ℤ} (hu : Odd u)
    (hcl : ∀ j, Clr k (K j) u) :
    ∃ u' : ℤ, Odd u' ∧ 0 < u' ∧ u' < 2 ^ (k + 3) ∧ ∀ j, Clr k (K j) u'

theorem residue_strict (k : ℕ) {K u : ℤ} (hu : Odd u) (h : Clr k K u)
    (hmid : ¬ ((2 : ℤ) ^ k ∣ K ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ K)) :
    (2 : ℤ) ^ k < (u * K) % 2 ^ (k + 3) ∧ (u * K) % 2 ^ (k + 3) < 7 * 2 ^ k

theorem margin_of_strict (k : ℕ) {K u : ℤ} (hu : Odd u) (h : Clr k K u)
    (hmid : ¬ ((2 : ℤ) ^ k ∣ K ∧ ¬ (2 : ℤ) ^ (k + 1) ∣ K)) :
    (8 : ℝ)⁻¹ + 1 / 2 ^ (k + 3) ≤ circDist ((K : ℝ) * ((u : ℝ) / 2 ^ (k + 3)))

theorem margin_at_instant (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ) (u : ℤ) (hu : Odd u)
    (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∀ i : Fin 8, i ≠ k →
      (8 : ℝ)⁻¹ + 1 / 2 ^ (e + 3) ≤ circDist (sep v k i ((u : ℝ) / (2 ^ (e + 3) * c)))

theorem lonelyAt_of_radius_clr (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ) (u : ℤ) (hu : Odd u) (hu0 : 0 < u)
    (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k)))
    (v' : Fin 8 → ℝ) (hclose : ∀ i, |v' i - v i| ≤ c / (2 * u)) :
    LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))

theorem radius_le (c : ℝ) (hc : 0 < c) (e : ℕ) (u : ℤ) (hu0 : 0 < u) (hlt : u < 2 ^ (e + 3)) :
    c / 2 ^ (e + 4) ≤ c / (2 * u) ∧ (u : ℝ) / (2 ^ (e + 3) * c) < 1 / c

theorem radius_of_clr (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ) (u : ℤ) (hu : Odd u) (hu0 : 0 < u)
    (hlt : u < 2 ^ (e + 3)) (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / (2 * u)) →
      LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
    (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
      LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
    (∀ v' : Fin 8 → ℝ, Function.Injective v' → (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
      LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
    (u : ℝ) / (2 ^ (e + 3) * c) < 1 / c

theorem reduce_subject (w : Fin 8 → ℤ) (k : Fin 8) (e : ℕ) {u : ℤ} (hu : Odd u)
    (hcl : ∀ i, i ≠ k → Clr e (w i - w k) u) :
    ∃ u' : ℤ, Odd u' ∧ 0 < u' ∧ u' < 2 ^ (e + 3) ∧ ∀ i, i ≠ k → Clr e (w i - w k) u'

theorem four_high_radius (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e : ℕ)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hlow : (Finset.univ.filter (fun i : Fin 8 => i ≠ k ∧ ¬ (2 : ℤ) ^ e ∣ (w i - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ u < 2 ^ (e + 3) ∧ (∀ i, i ≠ k → Clr e (w i - w k) u) ∧
      (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / (2 * u)) →
        LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
        LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (∀ v' : Fin 8 → ℝ, Function.Injective v' → (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
        LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (u : ℝ) / (2 ^ (e + 3) * c) < 1 / c

theorem layered_radius (v : Fin 8 → ℝ) (c : ℝ) (hc : 0 < c) (w : Fin 8 → ℤ)
    (hw : Function.Injective w) (hvw : ∀ i, v i = c * w i) (k : Fin 8) (e m : ℕ) (cut : ℕ → ℕ)
    (hc0 : cut 0 = e) (hcm : cut m = 0) (hdec : ∀ i < m, cut (i + 1) < cut i)
    (htop : ∀ i, i ≠ k → ¬ (2 : ℤ) ^ (e + 3) ∣ (w i - w k))
    (hgap : ∀ i, 0 < i → i < m → ∀ j, j ≠ k →
      (2 : ℤ) ^ (cut i - 1) ∣ (w j - w k) → (2 : ℤ) ^ cut i ∣ (w j - w k))
    (hsize : ∀ i < m, (Finset.univ.filter (fun j : Fin 8 => j ≠ k ∧
      (2 : ℤ) ^ cut (i + 1) ∣ (w j - w k) ∧ ¬ (2 : ℤ) ^ cut i ∣ (w j - w k))).card ≤ 3)
    (hmid : ∀ i, i ≠ k → ¬ ((2 : ℤ) ^ e ∣ (w i - w k) ∧ ¬ (2 : ℤ) ^ (e + 1) ∣ (w i - w k))) :
    ∃ u : ℤ, Odd u ∧ 0 < u ∧ u < 2 ^ (e + 3) ∧ (∀ i, i ≠ k → Clr e (w i - w k) u) ∧
      (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / (2 * u)) →
        LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (∀ v' : Fin 8 → ℝ, (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
        LonelyAt v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (∀ v' : Fin 8 → ℝ, Function.Injective v' → (∀ i, |v' i - v i| ≤ c / 2 ^ (e + 4)) →
        LandsBy v' k ((u : ℝ) / (2 ^ (e + 3) * c))) ∧
      (u : ℝ) / (2 ^ (e + 3) * c) < 1 / c

```

## What is established, at what level

Checked Lean result (compiler exit 0, axioms `[propext, Classical.choice, Quot.sound]` or a subset), pending the lead's serial check and independent review:

1. `landsBy_of_lonelyAt`: any injective `v`, any subject, any lonely `θ > 0`: the cascade from `firstReading v k` never exceeds `θ` and reaches a fixed point that is the first isolation, at or before `θ`.  (General; not dyadic-specific.)
2. `four_high_cap`, `layered_cap`: for `v = c·w` under each family's hypotheses, some odd `u > 0` with every reading clear at `u` and `LandsBy v k (u / (2^(e+3) c))`.
3. `four_high_nbhd_cap`, `layered_nbhd_cap`: adding `hmid`, one odd `u > 0` and a (non-explicit) neighbourhood of `v` in which every injective `v'` has `LandsBy v' k (u/(2^(e+3) c))`.
4. `four_high_radius`, `layered_radius`: adding `hmid`, an odd `u ∈ (0, 2^(e+3))` such that every real `v'` with `|v' i − v i| ≤ c/(2u)` for all `i` (in particular `≤ c/2^(e+4)`) has subject `k` lonely at `θ' = u/(2^(e+3) c)`; injective such `v'` have `LandsBy v' k θ'`; and `θ' < 1/c`.

Exact finite observation (not part of the proof; non-vacuity of the hypotheses only): `w = (1,3,5,7,11,13,15,19)`, subject index 0, `e = 0`: readings `2,4,6,10,12,14,18`, valuations `1,2,1,1,2,1,1` (so `htop`, `hlow`, `hmid` hold); clear odd `u ∈ (0,8)` are `1,3,5,7`; the cascade (exact `Fraction`, `c = 1`) lands at `1/16 ≤ 1/8`.  Script: `/private/tmp/claude-501/s/106533770926/scratchpad/capcheck/check.py` (scratch, `python3 -I`).

## Explicit complement (not proved here)

- Arrangements not of the form `c·w` with `w` integer injective, except the `v'` inside the neighbourhood / closed box around such a `v`.  Nothing about irrational arrangements outside those boxes.
- Readings outside the two families' valuation hypotheses; for the neighbourhood and radius forms, any reading of valuation exactly `e` (`hmid` fails).
- The landing is **bounded above, not located**: no statement of which iterate `N` lands, how many moves, or where in `(0, θ']` the first isolation is; the cap `θ'` can be loose (instance above: landing `1/16`, cap `1/8`).
- The `u` is the one produced by `four_high_clr` / `layered_clr` (reduced mod `2^(e+3)` in the radius module); no claim that it is the least clear odd numerator, nor that the radius `c/(2u)` or `c/2^(e+4)` is optimal.
- One subject at a time; no statement that one box serves all eight subjects.
- No consumer join: how `LandsBy` or the radius feeds the order-8 target (`LonelyRunnerAt8`) for arrangements outside these families is not addressed.
