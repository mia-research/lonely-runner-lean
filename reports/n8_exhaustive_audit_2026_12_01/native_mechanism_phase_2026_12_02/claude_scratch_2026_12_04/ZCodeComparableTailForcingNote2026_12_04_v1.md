Rules: 1, 2, 3, 4, 6, 7, 8, 9, 13, 15, 16, 18, 22.
# Comparable tail: the displacement of the isolation, in the framework's own objects — note, 2026-12-04 v1

Status: FINAL (delivered, not accepted). PARTIAL: sections 1 and 2 are source readings with quotations; section 3 reports that no displacement-form statement is supported, and why; section 4 marks the sentence NOT UNDERSTOOD. Complement: listed at the end.
[PROVISIONAL — rules-auditor unavailable] This worker has read, write and search tools only and could not spawn `rules-auditor`. The gate is owed (attempted 2026-12-04; the tool is not available in this worker context). Uncovered by any self-audit: the frame layers, i.e. whether the reference chosen in section 1 is the owner's intended one, and whether the rule mappings in section 2 read the rules as the owner means them.

No Lean. No compiler, script or run. Paths are relative to `/Users/trentpalelei/Desktop/Math Ex`. `D = reports/n8_exhaustive_audit_2026_12_01/native_mechanism_phase_2026_12_02`, `F = LonelyRunnerFresh/Fresh`, `S = LonelyRunner/LonelyRunner/LRC/Spec`. Grades: [L] a checked statement quoted at its stated scope (check status as recorded by the codex note and handover v13; this worker did not re-check anything); [OBS] my reading or derivation from quoted statements, with no new checked declaration; [CONJ] a conjecture; [OWED] needed and unsupplied.

What I did: read the contract v2, the three frame files, the codex note, `F/Framework.lean` and `F/Cascade.lean` in full; read `D/ComparableTailFirstMovesV1.lean`, `D/ComparableTailApplicationV1.lean` and `D/TailThirdHandoverV2.lean` in full; read `D/ZCodeTailKAnchorAfterDec4V3.lean` lines 1–340 and the declaration list for the rest; read `D/ZCodeTailKOneActiveDec4CoreV2.lean:140–155`; read `S/APGridView.lean` in full; read `F/Grid.lean:219–230, 340–426` and `F/Boundaries.lean:133–146`. Nothing else.

The family. "Member" below means `g : Fin 7 → ℝ` with `g 0 = 1`, `Monotone g`, the five strict comparisons, `51 < g 6`, `17 < g 5`, and `¬ SavedBandClearPoint g` (codex note §1, `D/ComparableTailFirstMovesV1.lean:14`). `ds = Finset.univ.image g`. Reading 1 is the normalized `d_min` reading: a disparity, not a stopped runner.

---

## 1. The reference

### 1a. What the paid sources fix

[L] `S/APGridView.lean:51`, `every_arrangement_viewed`:
```lean
theorem every_arrangement_viewed {ι : Type*} (m : ℝ) (hm : 0 < m) (d : ι → ℝ) (i : ι) :
    ∃! p : ℤ × ℝ, p.2 ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) ∧ d i = m * ((p.1 : ℝ) + p.2)
```
The file header (`S/APGridView.lean:8–14`) says that the reference `{m * n}` is "the AP/grid through the least reading", and that `ε` is the deviation. It adds (line 16): "This file says nothing about whether the isolation survives the deviation."
[L] `S/APGridView.lean:60`, `position_at_bound`: `d * (1 / (8 * m)) = ((gridIndex m d : ℝ) + gridDev m d) / 8`.
[L] `S/APGridView.lean:83`, `clear_iff_status`: with `ε ∈ [-1/2, 1/2)`, the position `(n + ε)/8` is clear iff `n % 8 ∈ {2,…,6}`, or `n % 8 = 1 ∧ 0 ≤ ε`, or `n % 8 = 7 ∧ ε ≤ 0`.
[L] `S/APGridView.lean:162`, `lonelyAt_iff_view` (for `v : Fin 8 → ℝ`, `t > 0`): `Arrangement.LonelyAt v k t ↔ ∀ i, i ≠ k → StatusOk (1 / (8 * t)) |v i - v k|`.

[OBS] Applied to a member at the normalized scale `m = 1`, which is the `d_min` reading:
- readings: `g i = n_i + ε_i`, with `n_i = gridIndex 1 (g i)` (the nearest integer, ties up) and `ε_i ∈ [-1/2, 1/2)`;
- residues: `n_i mod 8`. The anchor reading has `n_0 = 1` and `ε_0 = 0`: residue 1 with `ε ≥ 0`, so it is status-ok at the first instant `1/8`;
- the first instant `1/8` is `1/(8 d_min)` normalized. Reading `i` sits at `(n_i + ε_i)/8` laps there (`position_at_bound`).
So the reference this source fixes for a member is the integer grid `{n_i}` through the least reading, with deviations `ε_i`.

[L] The paid isolation results for AP and grid arrangements, at their exact statements:
- `F/Grid.lean:348`, `gridGlobalIsolation : GridGlobalIsolation`. `GridGlobalIsolation` is defined at `F/Framework.lean:95`: a grid `v₀ + idx j · d` with `CompleteResidues idx` is globally isolated at every `a/(8d)` with `IsCoprime a 8`.
- `F/Grid.lean:406`, `ap_globalIsolation_iff`: for `v j = v₀ + j·d`, `GloballyIsolatedAt v t ↔ ∃ a, IsCoprime a 8 ∧ t = a/(8d)`.
- `F/Grid.lean:224`, `deviation_survives`: hypotheses `hv : ∀ j, v j = v₀ + idx j · d + e j`, `hw : ∀ j, e j * a / d = w j` (with `w j` integers), and `hinj : CompleteResidues (fun j => idx j * a + w j)`; conclusion `GloballyIsolatedAt v (a / (8d))`.
- `F/Boundaries.lean:134`, `unit_lonely`: for integers `d` and `a` with `¬ 8 ∣ d` and `Odd a`, `1/8 ≤ distInt (d * (a/8))`.

### 1b. Which AP or grid arrangement a member deviates from: NOT FOUND

[OBS] I found no source that names an `IsAP` or `IsGrid` arrangement (`F/Framework.lean:79, 84`, which require `CompleteResidues` on indices of eight speeds) from which a member is a deviation **and** that carries a paid isolation instant onto the member. The reasons, each checked against the quoted statements:
1. The view `{n_i}` at scale 1 is a grid view, not an `IsGrid`. Nothing about a member forces the indices of the underlying arrangement to have complete residues mod 8. Handover v13 §2 says the same: "A general grid view can repeat residue classes: it is not automatically a complete residue grid with simultaneous isolation."
2. The AP with step `d_min` has readings `1,…,7` for an end subject. That arrangement is lonely at `1/8` (`unit_lonely` with `a = 1`, `d = 1,…,7`). A member has `g 5 > 17` and `g 6 > 51`, so its deviations from that AP are not small. `F/APNeighbourhood.lean:319` (`ap_isolation`) needs `|e n| ≤ ε ≤ 1/16` (header line only; I did not read the body), so it does not apply.
3. `deviation_survives` needs every `e j · a / d` to be an integer. No member hypothesis supplies this.
4. The view exists at every scale. At scale `1/(8T)`, "every reading status-ok" is, by `lonelyAt_iff_view`, loneliness at `T`. So a reference grid whose isolation instant is `T` is exactly a lonely instant at `T`. Choosing the reference after the fact would assume the conclusion. Rule 1 asks for a reference that comes first.

[OBS] The cycle. The anchor clear windows used by the paid modules are the laps of the `d_min` reading: `D/ZCodeTailKAnchorAfterDec4V3.lean:91`, `anchor_clear_label_window` (reading 1 is clear on `[k + 1/8, k + 7/8]`), and `:77`, `anchor_label_window` (reading 1 is in the way on `(k - 1/8, k + 1/8)`, with next opening `k + 1/8`). One normalized time unit is one full relative rotation of the `d_min` reading. In physical time this is `1/m`. I found no source that ties these windows to the full rotation of the physical slowest speed for this family: **NOT FOUND**. The subject's `d_min` reading is in general not the slowest speed.

[OWED] Join. `lonelyAt_iff_view` is stated for `Arrangement.LonelyAt` with `circDist` (repository `LonelyRunner`). The paid tail modules use `Fresh.Cascade.LonelyAt` with `distInt`. I found no checked statement connecting them in the files I read.

---

## 2. What changes, and what forces the handover

### 2a. Every lemma of the two framework files that constrains the sequence of actual steps

Definitions (`F/Framework.lean`):
- `:121` `InWay d t := distInt (d * t) < 1 / 8`.
- `:124` `nextOpening d t := ((⌈d * t - 1 / 8⌉ : ℤ) + 1 / 8) / d`.
- `:128` `IsMove` (quoted in the brief): either fix (no reader in the way and `t' = t`), or move to the opening of an active reader that is `≥` every active reader's opening.
- `:134` `CascadeFixes ds t₀ := ∃ seq, seq 0 = t₀ ∧ (∀ n, IsMove ds (seq n) (seq (n+1))) ∧ ∃ N, seq (N+1) = seq N`.

Lemmas (`F/Cascade.lean`), with their exact hypotheses:
- `:94` `exists_near_int (h : InWay d t) : ∃ k : ℤ, |d * t - k| < 1/8`.
- `:100` `nextOpening_eq (hk : |d * t - k| < 1/8) : nextOpening d t = (k + 1/8) / d`.
- `:112` `lt_nextOpening (hd : 0 < d) (h : InWay d t) : t < nextOpening d t`.
- `:121` `distInt_at_nextOpening (hd : 0 < d) : distInt (d * nextOpening d t) = 1/8`.
- `:131` `not_inWay_at_nextOpening (hd : 0 < d) : ¬ InWay d (nextOpening d t)`.
- `:140` `inWay_until_opening (hd : 0 < d) (h : InWay d t) (hts : t ≤ s) (hs : s < nextOpening d t) : InWay d s`.
- `:165` `nextOpening_le_of_lonely (hpos : ∀ d ∈ ds, 0 < d) (hl : LonelyAt ds s) (hts : t ≤ s) (hd : d ∈ ds) (hw : InWay d t) : nextOpening d t ≤ s`.
- `:175` `le_of_isMove (hpos) (hm : IsMove ds t t') : t ≤ t'`.
- `:182` `lt_of_isMove_of_ne (hpos) (hm : IsMove ds t t') (hne : t' ≠ t) : t < t'`.
- `:191` `isMove_le_of_lonely (hpos) (hl : LonelyAt ds s) (hts : t ≤ s) (hm : IsMove ds t t') : t' ≤ s`.
- `:201` `seq_le_of_lonely (hpos) (hl : LonelyAt ds s) (h0 : seq 0 ≤ s) (hmv : ∀ n, IsMove ds (seq n) (seq (n+1))) : ∀ n, seq n ≤ s`.
- `:211` `start_le_seq (hpos) (hmv) : ∀ n, seq 0 ≤ seq n`.
- `:225` `isMove_self_iff (hpos) : IsMove ds t t ↔ LonelyAt ds t`.
- `:237` `isMove_unique (h₁ : IsMove ds t t₁) (h₂ : IsMove ds t t₂) : t₁ = t₂`.
- `:251` `exists_isMove (ds) (t) : ∃ t', IsMove ds t t'`.
- `:268` `isMove_step (ds) (t) : IsMove ds t (step ds t)`.
- `:280` `cascadeSeq_isMove (ds) (t₀) (n) : IsMove ds (cascadeSeq ds t₀ n) (cascadeSeq ds t₀ (n+1))`.
- `:290` `seq_eq_cascadeSeq (hmv) : ∀ n, seq n = cascadeSeq ds (seq 0) n`.
- `:310` `isMove_mem_openings (hpos) (ht : 0 < t) (hl : LonelyAt ds s) (hts : t ≤ s) (hm : IsMove ds t t') : t' = t ∨ t' ∈ openingsUpTo ds s`.
- `:346` `exists_fixed_of_lonely (hpos) (ht₀ : 0 < t₀) (hl : LonelyAt ds s) (h0 : t₀ ≤ s) : ∃ N, cascadeSeq ds t₀ (N+1) = cascadeSeq ds t₀ N`. Its last step carries **[PROVISIONAL: counting tool]** in the source (`:343, :365`).
- `:373` `disparitySet_pos (hv : IsArrangement v) (k) : ∀ d ∈ disparitySet v k, 0 < d`.
- `:383` `isolatedAt_iff_lonelyAt : IsolatedAt v k t ↔ LonelyAt (disparitySet v k) t`.
- `:398` `bound_le_of_lonely (hm : m ∈ ds) (hmpos : 0 < m) (hl : LonelyAt ds s) (hs : 0 < s) : 1/(8m) ≤ s`.
- `:415` `fixed_is_first_isolation (hpos) (hm : m ∈ ds) (h0 : seq 0 = 1/(8m)) (hmv) (hN : seq (N+1) = seq N) : LonelyAt ds (seq N) ∧ ∀ s, 0 < s → LonelyAt ds s → seq N ≤ s`.
- `:430` `cascadeFixes_iff_isolation (hv : IsArrangement v) (hm : IsDmin v k m) : Isolation v k ↔ CascadeFixes (disparitySet v k) (1/(8m))`.

[OBS] What these lemmas say about the actual sequence, and nothing more:
- it is unique and always defined (`:237`, `:251`, `:290`);
- it never goes back (`:175`), and every non-fixing step moves strictly forward to an opening where its setter is clear (`:112`, `:131`);
- it fixes exactly at a lonely instant (`:225`);
- it never passes a lonely instant (`:191`, `:201`), so its first fix is the first lonely instant (`:415`).
No lemma in either file produces a lonely instant. Every one that concludes something about landing takes a lonely `s` as a hypothesis.

### 2b. The paid handovers: what changes, what forces each, and which rule each instances

[OBS] One point before the table. None of the four table theorems (`D/ComparableTailApplicationV1.lean:9`, `D/TailThirdHandoverV2.lean:135`, `D/ZCodeTailKOneActiveDec4CoreV2.lean:140`, `D/ZCodeTailKAnchorAfterDec4V3.lean:304`) uses the five comparisons, `aboveBand` or `sixthLarge`. Their hypotheses are pin, order and noBand, or the derived `NoSecondClear` together with every member `≥ 1`. So on the comparable family the paid handovers are exactly those of every pin/order/noBand input. The features that set the comparable family apart enter no paid explanation of its displacement.

The common force. [L] `D/ComparableTailFirstMovesV1.lean:18`: `¬SavedBandClearPoint g → NoFirstClear (univ.image g)`. [L] `D/ZCodeTailKAnchorAfterDec4V3.lean:57`: the same hypothesis gives `NoSecondClear`. [OBS] At any instant of `[1/8, 7/8] ∪ [9/8, 15/8]`, therefore, `LonelyAt` fails. By `isMove_self_iff` (`F/Cascade.lean:225`) the actual step is then not a fix. By `IsMove` (`F/Framework.lean:128`) it goes to the latest opening among the active readers. In every handover below, the handover is forced by **the noBand hypothesis together with the definition of the actual step**. It is not forced by a deviation from a named reference.

**H1. `1/8 → B`, setter `b`** (`D/ComparableTailFirstMovesV1.lean:54` via `D/ComparableTailApplicationV1.lean:9`; hypotheses: pin, `Monotone g`, `¬SavedBandClearPoint g`).
- What changes: the instant leaves `1/8` for `B = nextOpening b (1/8)`, with `1/8 < B < 9/56`. `b` is clear at `B`.
- What forces it: `1/8` is not lonely (noBand, `R = 1`). `b` attains the maximum active opening. `B < 9/56` comes from `b ≥ 1` (`first_opening_bound`, `:35`).
- [OBS] `b ≠ 1`: the anchor sits at `1/8`, where `distInt = 1/8` (`F/Cascade.lean:76`), so it is not in the way.
- Rule: **rule 2, first half**. The step is computed from the subject's own readings only, each reader tested individually against `1/8`. "The two neighbours binding": **NOT UNDERSTOOD**. No paid statement identifies `b` as a track neighbour of the subject at `1/8`. `b` is selected by its latest opening, not by its position.
- Rule 3, at reading level: `b`'s own opening and its clearance there (`F/Cascade.lean:121, 131`) depend on `b` and `t` alone. Changing any other reading leaves them unchanged. In physical form this needs the non-subject freezing join (handover v13 §2, `NativeOneReaderDeformation`). That join is paid by name but I did not read it, so it is [OBS], not quoted.

**H2. `B → C`, setter `c`, `c ≠ b`** (same theorem).
- What changes: `C = nextOpening c B`, with `B < C < 23/56`. `c` is clear at `C`. Some `e ≠ c` is active at `C`.
- What forces it: `B < 7/8`, so noBand applies. `c ≠ b` because `b` is clear at `B` (`:90`). `C < B + 1/4` comes from `c ≥ 1` (`opening_increment_bound`, `:46`).
- Rule: as H1 (rule 2, first half; neighbour part NOT UNDERSTOOD; rule 3 at reading level for `c`'s own opening).

**H3. `C → nextOpening e C`, `e ≠ c`, with the three-way split** (`D/TailThirdHandoverV2.lean:135`; same hypotheses).
- (a) `c` was initially active. Then `3b < c`, `b` is clear at `C`, and `e ≠ b` (`returned_second_excludes_first`, `:46`).
  - Feature: `c` was in the way at `1/8`, left, and re-entered by `B`.
  - What forces it: the first maximum gives `nextOpening c (1/8) ≤ B` (`captured_max`, `:37`). Re-entry after an exit needs travel `> 3/4` lap (`recapture_past_exit`, `:26`). `b` travels `< 1/4` lap to `B` (`captured_exit_data`, `:14`). Hence `3b < c`.
- (b) `e` is new relative to `b` and `c`.
  - Feature: a third reader is active at `C`.
  - What forces it: noBand at `C`, and the elimination of `e = c` (`c` is clear at its own opening).
- (c) `e = b`. Then `3c < b`, `c` was initially clear, and `c`'s original phase lies on the late face `K + 19/24 < c/8 ≤ K + 7/8` (`repeated_first_late_fresh`, `:79`).
  - What forces it: re-entry of `b` (travel `> 3/4`) against `c`'s travel `< 1/4`. If `c` had been active at `1/8`, its opening would equal `C > B`, contradicting the first maximum (`:117–123`).
- Rule:
  - (a) and (c) are inequalities between two readers' rates, forced by own-lap travel and the maximum. Rule 4 ("the faster separates every revolution") has the same shape: a lap of relative travel separates a reader from the subject. But `F/Cascade.lean:373` (`disparitySet_pos`), the only rule-4 statement in the two framework files, is not used in their proofs, apart from positivity, which the normalized family gets from pin/order. **Rule mapping for (a) and (c): NOT UNDERSTOOD.** The feature and the forcing are given above. At cascade level the mechanism is the same as H1/H2 (the same maximum rule). Whether that mechanism is rule 4, or a consequence of the `IsMove` definition that no rule names, has no derivation.
  - (b): rule 2, first half, as H1.

**H4. Second window, `9/8 → V₁ → V₂ → V₃`** (`D/ZCodeTailKAnchorAfterDec4V3.lean:304`; hypotheses: `NoSecondClear ds`, every member `≥ 1`).
- What changes: three non-anchor setters, with consecutive setters distinct, `V₁ < 11/8`, `V₂ < 13/8`, `V₃ < 15/8`. The anchor is clear at each of them. The same returned-second/repeated-first split holds.
- What forces it: `NoSecondClear` at each instant, and the maximum. The anchor is clear on `[9/8, 15/8]` (`:91`), so no setter is the anchor (`:327`).
- Rule:
  - The anchor's clear window `[9/8, 15/8]` is fixed by the anchor reading alone: **rule 3, at reading level**.
  - The translation of H1–H3 by one full rotation of the `d_min` reading repeats the same maximum rule at integer label `k = 1`. This is the same mechanism as H1–H3 (the V3 header, `:26–29`, and the statement compared line by line with `TailThirdHandoverV2.lean:144–147`).
  - Rule 1: **not an instance as stated**. The theorem starts at `9/8`. It does not show that the actual cascade from `1/8` visits `9/8` (codex note §2), so it does not carry the member's isolation anywhere.

**`step_or_lonely`** (`D/ZCodeTailKOneActiveDec4CoreV2.lean:140`; any `ds`, `P`): `LonelyAt ds P ∨ ∃ q ∈ ds, InWay q P ∧ IsMove ds P (nextOpening q P)`. [OBS] This restates `IsMove` together with `isMove_self_iff`. It names no rule beyond the definition of a step.

[OBS] Summary of 2b. In the paid table, what changes is the instant, which is carried forward one active opening at a time. What forces each change is noBand together with the maximum rule. The rate restrictions (H3 (a) and (c)) are what the maximum rule forces on which reader can come back. None of the handovers is derived as a consequence of a deviation from a reference arrangement, so **none is an instance of rule 1**. Rule 2 (first half) and rule 3 at reading level are instanced. Rule 2's neighbour clause and the rule-4 reading of the rate inequalities are NOT UNDERSTOOD.

---

## 3. Where the isolation goes

**No displacement-form statement is supported by the paid results.** [OBS] Reasons:
1. No reference arrangement (section 1b). Displacement form needs a named AP or grid arrangement with a paid isolation instant, and a deviation from it. The only reference the sources fix for a member is the grid view through the least reading, which is not an `IsGrid` with complete residues and carries no isolation. Choosing the reference grid at the landing scale is the same as supplying the landing (1b, item 4).
2. No landing. Every paid handover ends with "another reader is active", or with a conditional endpoint. Section 2a shows that the framework lemmas concluding a landing all take a lonely instant as a hypothesis.
3. No link between handovers and the view. No paid statement relates the setters `b, c, e, v₁, v₂, v₃` to the grid indices and deviations `(n_i, ε_i)` at any scale.

[CONJ] For the record, here is the displacement-form statement that would suffice, with its derivation. It is **not** supported, and it is not smaller than the codex note's `S_iso` restricted to `T ≥ 17/8`:

> D-conj: for every member there are an anchor label `k ≥ 2` and an instant `T ∈ [k + 1/8, k + 7/8]` such that, in the view at scale `1/(8T)`, every reading `g i = (1/(8T))(n_i + ε_i)` has ok status: `n_i mod 8 ∈ {2,…,6}`, or `1` with `ε_i ≥ 0`, or `7` with `ε_i ≤ 0`.

Derivation of a lonely instant from D-conj [OBS, with one owed join]:
1. `clear_at_instant_iff` (`S/APGridView.lean:154`) turns ok status into `ClearAt (g i * T)` for every `i`.
2. The `ClearAt`/`circDist` to `distInt` join gives `LonelyAt ds T`. [OWED: section 1b]
3. `exists_fixed_of_lonely` (`F/Cascade.lean:346`) gives a fix of the cascade from `1/8`, with `ht₀ : 0 < 1/8`, `hl`, and `h0 : 1/8 ≤ T` (from `k ≥ 2`). [PROVISIONAL: counting tool]
4. `fixed_is_first_isolation` (`:415`) identifies the fix as the first lonely instant.
5. Physical form: the join named in the codex note §3 (`v`, `IsArrangement v`, `k`, `IsDmin v k m`, image equality, `T ↦ T/m`) then `cascadeFixes_iff_isolation` (`:430`). I did not read the transport declarations the codex note names, so this step is cited from that note, not quoted.

D-conj has no "handovers that carry the isolation" clause, because no paid result supplies one. That is the missing part of displacement form, and it is the open core.

---

## 4. Rule-22 triple: "the comparable family has no clear point in the first two windows" [PROVISIONAL: covering]

[PROVISIONAL: covering] The claim this tag supports: no instant of `[1/8, 7/8] ∪ [9/8, 15/8]` is lonely for a member. The window bound is that interval union.

**(i) The feature that sets it apart.** [OBS] The sentence is the family's noBand field, read through `D/ComparableTailFirstMovesV1.lean:18` and `D/ZCodeTailKAnchorAfterDec4V3.lean:57`. It is a defining hypothesis, not a derived property.

It extends, by framework lemmas alone, to `(0, 17/8)`. [OBS] Derivation:
- `(0, 1/8)`: excluded by `bound_le_of_lonely` (`F/Cascade.lean:398`), with `1 ∈ ds` from `g 0 = 1`.
- `(7/8, 9/8)` and `(15/8, 17/8)`: the anchor is in the way there (`anchor_label_window`, `D/ZCodeTailKAnchorAfterDec4V3.lean:77`, `k = 1, 2`).
- The endpoints `7/8`, `9/8` and `15/8` are covered by noBand (`R = 7, 9, 15`).

Hence every lonely `T` of a member satisfies `T ≥ 17/8`. By `fixed_is_first_isolation`, so does the cascade's landing, if there is one.

The contrast with the AP: for the end-subject AP with step `d_min`, readings `1,…,7`, the instant `1/8` is lonely (`F/Boundaries.lean:134`, `a = 1`). The AP's isolation lies in label 0. A member's isolation, if it exists, lies at label `≥ 2` of the `d_min` reading's rotation.

**(ii) What forces the failure.** [OBS] Within the family, nothing is derived: the field imposes it. What it forces in the cascade is given in 2b. Every actual step from an instant of the windows is a genuine handover (`D/ZCodeTailKOneActiveDec4CoreV2.lean:153`, `D/ZCodeTailKAnchorAfterDec4V3.lean:234`). By `seq_le_of_lonely`, the cascade never passes the member's first lonely instant.

What is **not** derived: which reading blocks each instant of the windows, and why. In view terms, `lonelyAt_iff_view` (subject to the join, [OWED]) says that at every `t` in the windows some reading has a bad status at scale `1/(8t)`: residue 0, or residue 1 with `ε < 0`, or residue 7 with `ε > 0`. No paid statement names that reading from the speeds or the five comparisons.

**(iii) Same or different mechanism.** [OBS] At cascade level the blocking is the same maximum rule as everywhere (2b). Against the AP reference it is different: the AP is clear at label 0 by the φ(8) law, the member is blocked at labels 0 and 1, and no derivation says which feature of the member does the blocking.

**Verdict: NOT UNDERSTOOD.** (ii) is missing: the failure is assumed by the family's definition, not forced by a derivation from the speeds. (iii) has no derivation that connects the blocking to the comparable features.

---

## Not done, with what each item needs

- Section 1: an `IsAP`/`IsGrid` reference that comes first, for the family. NOT FOUND; it is the first missing object of displacement form.
- Section 1: the source tying the cycle to the physical slowest speed. NOT FOUND.
- Section 1 and section 3 step 2: the `circDist`/`distInt` join for `lonelyAt_iff_view`. [OWED]
- Section 2: rule 2's neighbour clause for setters `b, c, e`. NOT UNDERSTOOD.
- Section 2: rule-4 reading of `3b < c` and `3c < b`. NOT UNDERSTOOD.
- Section 2: rule-3 physical join via `NativeOneReaderDeformation`. Named, not read.
- Section 3: the handover clause of displacement form. No paid support.
- Section 3 step 5: the physical transports. Cited from the codex note, not read.
- Section 4: what forces the absence of a clear point in the first two windows, from the speeds. NOT UNDERSTOOD; this is the next step under rule 9.
- No termination argument, move count, density, coverage, recurrence or clock argument is offered anywhere in this note. Nothing from fewer runners, from a stationary-runner problem or from the literature is cited.
- Gate owed: `rules-auditor` on this note.
