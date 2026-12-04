# Record search — is a comparable arrangement with no clear point in the first two windows known to exist?

Brief: `D/ZCodeBriefRecordSearchSurvivor2026_12_04_v1.txt` (2026-12-04 v1). Rules: 1, 6, 8, 13, 15, 16, 18, 22.
Read-only record search. This file is the only file created or modified by this run. No lean, lake, checker, generator, certifier, cascade run or simulation was executed; no existing file was modified, renamed or deleted. The target path was checked before writing and did not exist (`ls` returned "No such file or directory").

Grades used as the brief defines: [L] = a checked Lean statement (check evidence named); [T n/N] = a recorded test; [OBS] = this search's own reading of the record; [OWED] = unsupplied assertion (the record's own marker where quoted). Every quoted sentence is verbatim. FINAL means delivered, not accepted; nothing here is complete or closed.

Paths: workspace = `/Users/trentpalelei/Desktop/Math Ex`; `R = reports/n8_exhaustive_audit_2026_12_01`; `D = R/native_mechanism_phase_2026_12_02`; `H = reports/n8_retrospective_2026_12_01`. Dates in brackets are file modification times observed by this search [OBS], except where a document states its own date.

## The object in the record's names

The family is defined only in recovered historical source. `H/recovered_branch/GlobalTailAssembly.lean:58-66` (identical copy at `H/recovered_source/Fresh/GlobalTailAssembly.lean`, namespace `Fresh.ChainBoxReplay`):

```lean
structure SurvivingGlobalTail (g : Fin 7 → ℝ) : Prop where
  noBand : ¬ BandClearPoint g
  aboveBand : 51 < g 6
  sixthLarge : 17 < g 5
  threeComparable : g 4 < (25 / 3 : ℝ) * g 3
  twoComparable : g 5 < 6 * g 4
  lastComparable : g 6 < 7 * g 5
  topComparable : g 6 < 27 * g 4
  fourthComparable : g 6 < 75 * g 3
```

- [OBS] Recheck status of this recovered module: `H/verification_summary.json` lists `"recovered_modules_checked": ["TailCommonLap", "TailLapBounds", "CascadeBlockGaps", "TailBlockSplit"]` — GlobalTailAssembly is NOT among the checked four; it is recovered and saved, with provenance in the retrospective manifests. `R/COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt` line 183: "Four recovered modules rechecked in isolated compatibility copies, with an existing `Fresh.Certs` namespace opened where needed; this was not a theorem-body repair in active sources." The `#print axioms survivingGlobalTail_of_failure` command at `GlobalTailAssembly.lean:117` is in the saved source; no current recheck record for this module was located.
- The window bound: `D/ComparableTailFirstMovesV1.lean:14-16` [L, check record `ComparableTailFirstMovesV1.check_v1.json` exit 0, axiom rows `propext, Classical.choice, Quot.sound`]:
```lean
noncomputable def SavedBandClearPoint (g : Fin 7 → ℝ) : Prop :=
  ∃ R : ℝ, 1 ≤ R ∧ R ≤ 15 ∧ (R ≤ 7 ∨ 9 ≤ R) ∧
    ∀ i, (1/8 : ℝ) ≤ distInt (g i * (R/8))
```
This is described as "[OBS] Exact source shape of BandNoCarve.BandClearPoint, kept report-local to avoid importing its unchecked historical assembly closure" (`ComparableTailFirstMovesV1.lean:12-13`), and matches `BandNoCarve.lean:37` as quoted in `R/batch4_integration_source_evidence_v1.json:283`: `∃ s : ℝ, 1 ≤ s ∧ s ≤ 15 ∧ (s ≤ 7 ∨ 9 ≤ s) ∧ ∀ i, (1 / 8 : ℝ) ≤ distInt (g i * (s / 8))`.
- Name "Residual": `D/ZCodeComparableTailTarget2026_12_04_v1.md:44` (2026-12-04 13:40) [OBS]: "Below `Residual g` is NOTE SHORTHAND for these eight fields with the report-local `SavedBandClearPoint` in place of `BandClearPoint`; their displayed existential definitions coincide (`D/ComparableTailFirstMovesV1.lean:14`, `F/BandNoCarve.lean:37`). It is not a new Lean definition or import." [OBS] The wording "is NOTE SHORTHAND" is ambiguous as written; the surrounding sentences make clear `Residual g` is an in-note shorthand for the eight fields, not a Lean declaration.
- The record also describes the family without the name: `R/ACTUAL_REMAINING_WORK_v2.md:23` (2026-12-01): "[TREE] Existing slow-cap, two-/three-fast, narrow-core and separated-rate results already remove those sectors. The global surviving tail carries, among its exact conditions, g0=1, monotonicity, g6>51, g5>17, g5<6g4 and g6<7g5. It also retains g4<(25/3)g3, g6<27g4 and g6<75g3. This is why merely applying the same fast-reader append again does not finish the survivor." And `R/batch5_tail_residual_reconciliation_v1.md:24` (2026-12-01): "[PROVISIONAL: covering] Historical SurvivingGlobalTail S includes¬BandClearPoint,above51,second-fastest>17 and all five comparability inequalities:g4<(25/3)g3,g5<6g4,g6<7g5,g6<27g4,g6<75g3. Its source construction at55835d2b:68 takes failure of **ClearAnyTime**, derives noBand, uses the bounded/slow theorems, then comparable_top_of_failure. Failure of the bounded-window conclusion is not silently strengthened to failure of any positive-time witness."

---

## Q1. Does the record exhibit a concrete arrangement in this family, by exact speeds or readings? If so: where, from which cascade run, and where the cascade landed for it.

**NOT FOUND.** No file in the searched record exhibits a concrete arrangement (exact speeds or readings) asserted to be a member of this family, and no cascade run on a member exists in the record.

Near-miss, explicitly excluded from membership — `D/comparable_tail_handover_v1.md:34` (2026-12-02 19:41):

> "The survivor's inequalities do not themselves imply the pair/triple ratio hypotheses. As a rational witness to that algebraic point (not asserted to be in a near-kernel or a no-band family), `(g₀,…,g₆)=(1,2,4,6,10,20,80)` is ordered, has `g₆>51,g₅>17`, and satisfies all five displayed strict comparable inequalities, while `g₆>3g₅`."

[OBS] This tuple satisfies the five inequalities and 51<g₆, 17<g₅, but the record expressly does not assert it has noBand ("not asserted to be in ... a no-band family"), so it is not a recorded member.

Absence statements in the record about members and runs:

- `D/claude_scratch_2026_12_04/ZCodeComparableTailForcingNote2026_12_04_v1.md` (2026-12-04; delivered per `zcode_runs/claude_tail_forcing_v1.stdout.log:21`, "I compiled and ran nothing."), section 1 heading: "**1. The reference: NOT FOUND.**" and `zcode_runs/claude_tail_forcing_v1.stdout.log:32`: "None of the four paid theorems in the codex table uses the five comparisons, `aboveBand` or `sixthLarge`."
- Root's grade of those absences, `R/zcode_runs/owner_report_2026_12_04_v17.txt:6` (2026-12-04 18:02): "[OWED] I have not confirmed them. They are absences, and confirming an absence takes a search of the full record. The record search running now covers part of that."
- No cascade run on the family: `D/comparable_tail_handover_v1.md:40` (2026-12-02): "No new population, numeric sample, generic theorem, Lean source, or compiler run was added for this audit." `D/ZCodeComparableTailTarget2026_12_04_v1.md:4`: "[OBS] Source analysis only; no compiler, experiment, population or proof run." `R/zcode_runs/owner_report_2026_12_04_v12.txt:29` (2026-12-04 17:47): "The pattern step needs the cascade's own landings on comparable tuples. The Codex goal text forbids new cascade runs."

Searches run for Q1 (all under the workspace root unless noted; counts are matching lines):

1. `grep -rn "SurvivingGlobalTail" docs/n8` → 0. Same on `reports/n8_exhaustive_audit_2026_12_01` → 131; on `reports/n8_retrospective_2026_12_01` → 10.
2. `grep -rniE "satisf(y|ies|ying) SurvivingGlobalTail" reports/n8_exhaustive_audit_2026_12_01 reports/n8_retrospective_2026_12_01 --include="*.md" --include="*.txt" --include="*.lean" --include="*.json"` → 0.
3. `grep -rn "1,2,4,6,10,20,80\|1, 2, 4, 6, 10, 20, 80" reports/n8_exhaustive_audit_2026_12_01 docs/n8` → 1 (the handover v1 disclaimer above).
4. `grep -rni "comparable tail" docs/n8` → 0; on `reports/n8_exhaustive_audit_2026_12_01` → 235.
5. `grep -rn "ClearAnyTime" docs/n8` → 0; `grep -rln "SurvivingGlobalTail" docs` → none.
6. `grep -rn "27g4\|75g3\|27 g4\|75 g3\|25/3 g3\|(25/3)" docs/n8` → 1, unrelated (`RUNNING_LOG_order8_v1.md:11774`, a six-reader closure point, not this family).
7. `grep -rn "above51\|above 51\|51<g6\|51 < g6\|g6>51\|g6 > 51" R --include="*.md" --include="*.txt"` → hits are all domain/sector routing statements (TailStrip49Kernel, TailTwoFastKernel, cap51 packaging), none exhibits a member tuple.
8. `grep -rni "survivor" docs/n8` → 314 lines; inspected samples show different senses (DFS "survivors", `FirstLap.extremal_survivor`, `ap_every_direction_survivor`, survivor cells/points of one-multiple cells), none this family.
9. `grep -rni "survivor famil\|surviving famil\|residual famil\|the survivor is\|the survivor has\|no member\|no witness\|no example\|no concrete\|no known" R H` filtered to survivor/residual/comparable/tail lines → only the absence statements quoted above.
10. `grep -rn "comparable tuple\|comparable arrangement\|comparable input\|comparable g" R --include="*.md" --include="*.txt" --include="*.lean"` → only universally-quantified or negative mentions, no concrete member.

---

## Q2. Does the record say that the family is empty, that it is not empty, or that this is undecided?

**The record says it is undecided, at the latest date; no sentence asserts emptiness or nonemptiness as fact.** [OBS]

Strongest existing statement (latest owner report, `R/zcode_runs/owner_report_2026_12_04_v17.txt:38`, 2026-12-04 18:02):

> "[OWED] Whether a comparable arrangement with no clear point in the first two windows is known to exist. I have not established it. Before any study is proposed, the record is being searched for it (docs/n8, the handover, the retrospective, the saved landing data): a read-only packet is running. If the record shows none exists, the premise is true and "the family is empty" is the target. If it exhibits one, the premise is false as stated, and the tail has to be stated at isolation strength."

Earlier same-day statement, `R/zcode_runs/owner_report_2026_12_04_v14.txt:25` (2026-12-04 17:57):

> "Not found in what I read today: whether a comparable arrangement with no clear point in the first two windows is known to exist. If none exists, the premise is true and "the family is empty" is the target. If one exists, the premise is false as stated, and the tail has to be stated at isolation strength."

The emptiness claim exists in the record only as a tagged provisional reading of what the canonical tail premise would demand, `R/zcode_runs/owner_report_2026_12_04_v17.txt:36` (and identically v14:23, v15:36, v16:36):

> "[PROVISIONAL: covering] My reading of those four together, with the window bound as the covering step: the premise says that every disparity set with a reading above 49·d_min has a lonely instant in the first two windows. The comparable family has none there by definition. So for it, the premise says that the family is empty. That is stronger than an isolation. Your anchor says the conjecture needs only an isolation, and Actual Remaining Work v3 adds no fixed time window as a condition of n=8."

Corroborating structural remark, `D/ZCodeComparableTailTarget2026_12_04_v1.md:76` (2026-12-04 13:40) [record's grade OBS]:

> "[OBS] In particular, arbitrary-time `LonelyAt` gives a cascade fixed point through the existing bridge but supplies no first-two-window position. On `Residual g`, a first-two-window landing would itself contradict its noBand field. Thus proving residual emptiness for this stronger route is stronger than `S_iso`; noBand plus eventual clearance is not contradictory."

And the mechanism-status marker, same file :84: "[OWED] No derivation identifies the universal witness mechanism as the same extension or a different one. Under rule 22 the comparable witness mechanism is **NOT UNDERSTOOD**; shifted algebra alone does not settle that question."

The run authority registered this very question, `R/ZCODE_CURRENT_RUN.json` (2026-12-04 18:03), `tail_premise_question_2026_12_04.owed`: "[OWED] whether a comparable arrangement with no clear point in the first two windows is known to exist: the record search is running."

[OBS] No sentence found anywhere in the searched record asserts the family is empty, or that it is not empty, as an established fact. The direction of derivation is recorded as failure → structure (`GlobalTailAssembly.lean:68-77`, `survivingGlobalTail_of_failure`), which is a conditional over the family, not a membership result.

---

## Q3. In the record's own words, what did the cascade do on members of the family: landing label, handovers, setters? Cite the strongest existing statement.

**No cascade run or landing exists for any member. The strongest existing statements are checked Lean theorems that derive the first two/three forced handovers and their setters from the family premises (pin/order/noBand); they do not reach a landing.** [OBS]

Strongest universal-input statements, all in D, all exit 0 with only `propext, Classical.choice, Quot.sound` printed (check records adjacent to each source):

1. `D/ComparableTailApplicationV1.lean:9-19` [L], `normalized_tail_forced_two_handovers` — hypotheses exactly `g 0 = 1`, `Monotone g`, `¬ SavedBandClearPoint g`; conclusion (verbatim, lines 11-19): "∃ b ∈ Finset.univ.image g, ∃ c ∈ Finset.univ.image g, let B := nextOpening b (1/8), let C := nextOpening c B, b ≠ c ∧ InWay b (1/8) ∧ InWay c B ∧ IsMove (Finset.univ.image g) (1/8) B ∧ IsMove (Finset.univ.image g) B C ∧ 1/8 < B ∧ B < 9/56 ∧ B < C ∧ C < 23/56 ∧ ¬ InWay b B ∧ ¬ InWay c C ∧ ∃ e ∈ Finset.univ.image g, e ≠ c ∧ InWay e C". Header comment (:6-8): "Direct application to the ordinary pin/order/noBand premises of each historical comparable-tail consumer. No near-kernel or core-clear hypothesis is needed for these first two actual handovers."
2. `D/TailThirdHandoverV2.lean:132-147` [L], `normalized_tail_third_handover` — same three hypotheses; docstring: "Every normalized noBand tail has a third actual maximum-selected move. Repeating b is possible only through the late-fresh c branch; an initially captured c instead forces a genuinely different third setter." Conclusion includes `IsMove ds C (nextOpening e C)` and the exact split: `(InWay c (1/8) → 3*b<c ∧ ¬ InWay b C ∧ e≠b)` or `(e=b ∧ 3*c<b ∧ ¬ InWay c (1/8) ∧ ∃ K : ℤ, (K : ℝ)+19/24<c*(1/8) ∧ c*(1/8)≤(K : ℝ)+7/8 ∧ |c*B-((K : ℝ)+1)|<1/8)`.
3. `D/ZCodeTailKAnchorAfterDec4V3.lean` [L], `second_window_forced_three_handovers` (docstring :300-303): "Exact re-firing of the paid `ComparableTailFirstMoves` + `TailThirdHandover` three-handover mechanism on the shifted second anchor window `(9/8, 15/8)` under `NoSecondClear ds`: forces three consecutive non-anchor actual moves `9/8 -> V1 -> V2 -> V3 < 15/8` with the exact same third-setter split." Its `NoSecondClear` is supplied on the whole pin/order/noBand family by `saved_noBand_supplies_second_clear_exclusion` (per `D/ZCodeComparableTailTarget2026_12_04_v1.md:57`), with the caveat "Does not show the original cascade visits 9/8."
4. Canonical-index join: `D/ZCodeTailCanonicalHandoversDec4V4.lean` [L] (check record exit 0; frontier `IntegratedNativeResultsV45` per `R/ZCODE_CURRENT_RUN.json`), theorems `canonical_initial_three_handovers` and `canonical_anchor_three_handovers`. Header (:7-16): "Canonical assembly of targets 1 and 2 of ZCodeComparableTailTarget2026_12_04_v1. The seven numerical guards below are exactly the note's residual guards; the paid producers need only pin/order/noBand, so those guards are unused. Normalized 1 is the smallest disparity reading. Physical per-subject use still requires arrangement, subject, positive d_min, normalized-image equality and time rescaling; this module does not perform that join." [OBS] The independent review of this non-use, `R/zcode_runs/codex_anchor_v1.stdout.log:901` (2026-12-04 17:59): "The guards make the statements narrower than the paid producers' input class, and exactly match the note's residual family ... VERDICT: disclosed; narrower-but-faithful."

The record's own summary of what this establishes, `R/COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt:48` (2026-12-04):

> "The general tail has two consecutive actual maximum-opening moves derived from pin/order/noBand, and paid third-handover/repeated-first resolutions. The first-return, newly involved reader and later prefix results extend these states. They are not merely sampled endpoint patterns. However, a possible opening or its phase identity never establishes that it was actually selected."

Setters and endpoints in the record's own words (source-level derivation, `D/comparable_tail_handover_v5.md:12-16, 18-22`, 2026-12-02 20:00): first setter `b` with label `J=label(b/8)`, move `B=(J+1/8)/b`, maximum-exit comparisons "`(label(d/8)+1/8)*b ≤ (J+1/8)*d`" for every d; "This is the actual cascade setter, not a chosen proxy reader."; bounds "`1 < R₁ < (8J+1)/(8J−1) ≤ 9/7 < 7`"; at B, second setter c with "`C=(bB+label(cB)-J)/c=(label(cB)+1/8)/c`" and "`1 < R₁ < R₂=8C < R₁+2 < 23/7 < 7`"; and :40: "This derives two real consecutive handovers and the next activation from each residual tuple, with exact max comparisons and equality boundaries. ... It does not determine which reading is active at B or C, or prove the whole core clear there; in fact the saved noBand premise proves the whole core is **not** clear at these endpoints."

Landing label: none. `D/ZCodeComparableTailTarget2026_12_04_v1.md:74`: "[OBS] ... No cited statement supplies the existential lonely alternative for EVERY residual input. A third active reader is not a clear point, and an outsider is not isolation." And the open-core marker :94: "| 3 / [OWED], core NOT UNDERSTOOD | Every pin/order/Residual input ... | `∃ T>0, LonelyAt ds T` — `S_iso` itself. ... |".

Conditional return-law facts that exist (physical, gated on an unsupplied lift), `D/comparable_tail_handover_v5.md:44-48`: if the first setter returns with positive advance, "`3*c < b`; c's advance from T to B is exactly one; `label(c*T)+19/24 < c*T`", with "[TREE / conditional] ... The first-two finite-set handovers alone do not supply that lift." (:63).

---

## Q4. Is there a saved dataset of cascade landings that covers this family (name, size, location), so that the question could be answered from existing data without a new run?

**NOT FOUND — no located saved dataset of cascade landings covers this family.** [OBS] Datasets located, with the record's own scope statements:

1. `R/batch2_landing_instances_v1.jsonl` — the largest landing dataset in the audit: "`batch2_landing_instances_v1.jsonl` records **every one of the 30,088 instances** in the existing three-family ledger: declaration, path/line/hash, exact baseline speeds, subject, reader enumeration, rational speed/reading radii, component endpoints/margins, horizon, exact inst_arr statement, local constructor and coverage statement." (`R/batch2_landing_semantics_v1.md:24`, 2026-12-01). Families Cert 1,024 / CertRR 5,262 / CertRS 23,802; speed radii 1/92,160 to 1/1,464 (`batch2_landing_instance_summary_v1.json`). [T 30088/30088 lines parsed by this search] Computed from every record: maximum baseline speed component 16, maximum baseline reading 15. [OBS] A family member has `51 < g 6`, so no instance ball of that dataset can contain one; the dataset does not cover the family.
2. Band-campaign saved data, per the log record quoted at `R/batch4_owed_log_refs_v1.txt:54` (quoting `docs/n8/RUNNING_LOG_order8_v1.md:22882`, E983, 2026-11-28): "the [17,23) 2,030 window leaves, the [29,41) ~4,100 leaves/17 types, the [25,29) 471,529 schema-2 rows, the [41,49) dumps (decided but unrecorded), and the X24 (23,25) genuine residue ... The tail, per the cascade brief: already reduced by the kernel-clean [49,51] strip + `tailBelow17_of_above51` to the above-51 branch". [OBS] All saved band data lie at readings below 51; the above51 residual — where the family lives — is explicitly the branch those data do not cover ("The above51/residual mathematical hypotheses remain separate", `R/BATCH2_RESULTS_v2.md:12`).
3. Fixed 25–29 domain reconciliation: "The fixed saved-piece union has now been reconciled on all 75,897 original parents: 6,761 full sorted parent domains are covered, and 69,136 contain admissible open omissions; 1,380,920 symbolic sorted residual cells are retained" (`R/ACTUAL_REMAINING_WORK_v4.md:25`, 2026-12-02, [PROVISIONAL: covering — existing bounded-band implementation]). [OBS] That domain is the 25–29 band, below the family's 51 < g6.
4. h1 package: "H1Caps234JoinV2 connects every one of the 234 exact saved closed boxes to physical per-subject isolation" (`COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt:37`); `BandCertData6`'s `BandRange` is "all seven readings in `[1,49]`" (`D/ZCodeComparableTailTarget2026_12_04_v1.md:21`). [OBS] Again bounded below 51.
5. Root1/Root2 saved residual cells: "all 6 saved residual cells" / "all 7 saved residual cells" over parents `(2,2,4,5,7,25)` / `(2,2,4,6,7,25)` (`COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt:42-43`). [OBS] Bounded far below the family.

Corroborating record statements: Claude's negative finding "the comparable conditions enter nothing paid" (`zcode_runs/claude_tail_forcing_v1.stdout.log:32`), held [OWED]-unconfirmed by root (v17:6); and `R/ACTUAL_REMAINING_WORK_v1.md:25` / `v2.md:25` (2026-12-01): "What remains at these consumers is a forced clear witness over the rest of their full stated domains."

The running root also names "the saved landing data" as one of the places this question must be searched (`owner_report_2026_12_04_v17.txt:38`, quoted in Q2); the above is what that search found. Searches run for Q4: `find reports/n8_exhaustive_audit_2026_12_01 docs/n8 -iname "*landing*" -type f` (list inspected: batch2 landing files, isolated Lean logs, Root1/Parent2529 Lean modules — none a survivor-family dataset); `find R -maxdepth 1 -name "*.csv" -o -name "*.jsonl"` (9 files; only batch2_landing_instances_v1.jsonl is landing data); `grep -rn "30,088\|30088"` (8 files, all batch2/audit accounting); the D-directory `.jsonl` files are worker CLI stream logs, not cascade data.

---

## Q5. Where does the record forbid or permit new exact cascade runs on this family?

Forbids (all currently in force):

1. `R/ACTIVE_WORKFLOW.json` (updated 2026-12-04T08:03Z), `constraints[0]`: "No new vectors, populations, sweeps, cascade/certifier/generator runs." The same file's `goal_draft` field records: `"status": "ACTIVATED by user; historical draft footer superseded by registered Goal"`.
2. The registered Goal's text, `R/CASCADE_GOAL_DRAFT_v2.txt:7` (file dated 2026-12-03 22:33; footer "Activation status: DRAFT ONLY" is historical per v13:27): "Respect existing no-new-vectors/populations/sweeps/cascade/certifier/generator restrictions and no active proof/data/audit-manifest/SQLite edits or commits."
3. Wind-down handover, `R/COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt:130` (2026-12-04): "Submitted and checked files are immutable, including whitespace. New fixes use new versions. No canonical proof/data/audit manifest/SQLite edits or commits are authorized. Canonical audit remains stopped. No new vectors/populations/sweeps/cascade/certifier/generator runs." Also :11: "The owner requested resource wind-down: let started work finish, do not start new processes ... No new research, compiler, review job or external-worker run was started in this wind-down."
4. `R/CURRENT_STATE.json`, `winddown_2026_12_04` (2026-12-04): `"instruction": "Let started work finish; do not start new processes; comprehensive handover after all reports."`, `"new_jobs_allowed": false, "refill_enabled": false`.
5. Rule 22, `docs/n8/RULES_n8_v5.md:31` (2026-11-01): "If any of the three is missing, the item is marked **not understood**, and it becomes the next step (rule 9) before any new run, sweep or population is proposed."
6. Root's statement of the restriction as applied to this family, `R/zcode_runs/owner_report_2026_12_04_v12.txt:29` and identically `v13.txt:29` (2026-12-04): "The pattern step needs the cascade's own landings on comparable tuples. The Codex goal text forbids new cascade runs. My recommendation: one bounded study of the comparable family in exact rationals, with outputs in the report tree and proof data untouched. Say whether that is allowed."
7. Run authority, `R/ZCODE_CURRENT_RUN.json` (2026-12-04 18:03), `active_item.next`: "Put the tail-premise question and the cascade study to the owner; no study before the record search returns." This run (`record_search_survivor`) is listed in that file's `running_run_ids`.

Permits / pending (nothing granted yet):

8. Owner decision pending — `owner_report_2026_12_04_v17.txt:42` (2026-12-04 18:02): "If the record search does not settle it: allow one bounded study of the comparable family in exact rationals, outputs in the report tree, proof data untouched. [PROVISIONAL: covering] Its questions, whether such a tuple exists and where the cascade lands on it, rest on the window bound. I am not asking for it before the record search returns." (The request in this form appears from v14:29 through v17:42; v12/v13 ask "Say whether that is allowed.") [OBS] No owner answer to this request was found in the searched record.
9. General framework permission for cascade reruns in the exception-understanding context, `R/OWNER_FRAMEWORK_ANCHOR_v1.txt:35` (owner's framework text; file saved 2026-12-03 22:32): "Exceptions come first. An exception is understood before anything is built on it: what marks it, what forces where its isolation lands, and whether it is the same mechanism or a new one. The tool for this is to move one runner at a time and rerun the cascade." [OBS] The wind-down restrictions above govern whether any run may currently be started; this anchor states the method, not current authorization.
10. Method-level rules pointing at testing when work resumes: `docs/n8/RULES_n8_v5.md:23` rule 9: "What the cascade does that is not understood is the next test; 'what it doesn't show' is the next target (M040)."; :24 rule 10: "Test new arrangements, not restatements ..."; :28 rule 14: "Full data sets, not half sets (M054). The cascade is deterministic: nothing is random (M049)."
11. Tagged-tool permission (not cascade runs), `R/ACTUAL_REMAINING_WORK_v3.md:35` (2026-12-02): "The October5 permission for explicitly tagged counting/covering tools is retained. It does not silently authorize density, imported templates, or a uniform ceiling as the governing explanation."

---

## Search coverage statement

Searched in full per the brief: `docs/n8` (1,118 files; keyword greps over all of it plus targeted reads); `reports/n8_exhaustive_audit_2026_12_01` including the three named files read in full (`COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt`, `ACTUAL_REMAINING_WORK_v3.md`, `ACTUAL_REMAINING_WORK_v4.md`) and `ACTUAL_REMAINING_WORK_v1/v2.md`; `reports/n8_retrospective_2026_12_01` (66 files; `recovered_branch/GlobalTailAssembly.lean` read in full, `verification_summary.json`, `recovered_finish_manifest.json`, `evidence_index.json` read); headers and relevant bodies of the D Lean files whose names contain Tail, Surviving or Residual (165 `.lean` files matched the name filter and were enumerated; `ComparableTailFirstMovesV1.lean`, `ComparableTailApplicationV1.lean`, `TailThirdHandoverV2.lean`, `ZCodeTailKAnchorAfterDec4V3.lean`, `ZCodeTailCanonicalHandoversDec4V4.lean` read at the quoted locations, with their `check_v1.json` records parsed; no D file name contains "Surviving"). Also read: `docs/n8/RULES_n8_v5.md`, `R/CASCADE_GOAL_DRAFT_v2.txt`, `R/OWNER_FRAMEWORK_ANCHOR_v1.txt`, `R/ACTIVE_WORKFLOW.json`, `R/CURRENT_STATE.json` (extracted fields), `R/WINDDOWN_COMPLETION_2026_12_04_v1.json`, `R/ZCODE_CURRENT_RUN.json`, `R/zcode_runs/owner_report_2026_12_04_v12.txt`–`v17.txt`, `codex_tail_target_v1.final.txt`, `claude_tail_forcing_v1.stdout.log`, `D/next_two_review_paid_matches_v2.md`, `R/target_routes_reconciliation_v1.md`, `R/batch5_tail_residual_reconciliation_v1.md`, `R/batch2_landing_semantics_v1.md`.

One broad grep (`grep -rni "satisfying SurvivingGlobalTail..." over reports+docs without --include filters) exceeded the 120 s command timeout and was re-run with `--include` filters, returning 0; a duplicate unfiltered variant completed in the background with results consistent with the filtered runs (no member found).

## Bottom line

- Q1: NOT FOUND — no concrete member, no cascade run on a member. [OBS]
- Q2: Undecided per the latest record (`[OWED] ... I have not established it.`, owner_report v17, 2026-12-04); emptiness appears only as a [PROVISIONAL: covering] conditional reading, never as fact. [OBS]
- Q3: Strongest statements are the checked theorems `normalized_tail_forced_two_handovers` (D/ComparableTailApplicationV1.lean:9) and `normalized_tail_third_handover` (D/TailThirdHandoverV2.lean:135), plus the shifted-window `second_window_forced_three_handovers` (D/ZCodeTailKAnchorAfterDec4V3.lean:303): two/three forced actual maximum-opening handovers with setters b, c, e from pin/order/noBand alone; no landing label exists for any member. [L for the theorems; OBS for the summary]
- Q4: NOT FOUND — no saved landing dataset covers the family; the largest (batch2_landing_instances_v1.jsonl, 30,088 instances) tops out at baseline reading 15, and all saved band data stop below the above51 residual where the family lives. [OBS on computed bounds; quoted scope statements as cited]
- Q5: Forbid: ACTIVE_WORKFLOW/CASCADE_GOAL (registered)/v13 wind-down/CURRENT_STATE winddown ("No new vectors, populations, sweeps, cascade/certifier/generator runs"; "new_jobs_allowed": false) and rule 22's no-new-run-before-understanding gate; permit: nothing granted — a bounded exact-rational study of the family is requested and explicitly awaits the owner, gated on this record search returning ("no study before the record search returns", ZCODE_CURRENT_RUN.json, 2026-12-04). [OBS on quotes as cited]
