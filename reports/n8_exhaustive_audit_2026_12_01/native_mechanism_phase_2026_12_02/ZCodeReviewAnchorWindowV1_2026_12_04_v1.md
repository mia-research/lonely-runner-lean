APPROVE-WITH-NOTES

Independent fresh-context review — ZCodeTailAnchorWindowDec4V1.lean, correctness and framework frame.
Reviewer: separate fresh-context review agent. Review only: no repair, no existing file modified, no lean, lake, checker script or language server run. Read/search/hash only; the sole write is this file, which did not exist before this review (checked).
Date: 2026-12-04. Brief: ZCodeBriefReviewAnchorWindowV1_2026_12_04_v1.txt (rules 1, 6, 7, 8, 9, 13, 15, 16, 18, 22).
Read in full first: ZCodeWorkerContract2026_12_04_v2.txt and the three frame files it names (OWNER_FRAMEWORK_ANCHOR_v1.txt, docs/n8/RULES_n8_v5.md, COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt), then the codex task brief ZCodeBriefCodexAnchorWindow2026_12_04_v2.txt, the subject ZCodeTailAnchorWindowDec4V1.lean with ZCodeTailAnchorWindowDec4V1.check_v1.json and ZCodeTailAnchorWindowDec4V1.check_v1.log, its own record_v1.json, the V4 source it extends (ZCodeTailCanonicalHandoversDec4V4.lean, target 2), its review (ZCodeReviewCanonicalHandoversV4_2026_12_04_v1.md), the target note (ZCodeComparableTailTarget2026_12_04_v1.md), the paid producer (ZCodeTailKAnchorAfterDec4V3.lean) with its own parent (ZCodeTailKOneActiveDec4CoreV2.lean) and the framework file LonelyRunnerFresh/Fresh/Cascade.lean.

Counts: BLOCK 0, MAJOR 0, MINOR 2.

## Findings

| id | file:line | severity | verbatim quote | why |
|---|---|---|---|---|
| F1 | ZCodeTailAnchorWindowDec4V1.lean:48 (vs ZCodeTailKAnchorAfterDec4V3.lean:314) | MINOR | "(9 : ℝ) / 8 < T (n+1) ∧ T (n+1) < (11 : ℝ) / 8 ∧" against the paid "(9 : ℝ) / 8 < V1 ∧ V1 < (11 : ℝ) / 8 ∧" | The review question asks whether the six inequalities carry "9/8 by T n". Five of the six transport V1/V2/V3 to T (n+1)/T (n+2)/T (n+3) exactly as asked; the lower endpoint of the FIRST inequality keeps the literal constant (9 : ℝ)/8 instead of T n. This is not a mathematical gap: the entry hypothesis "entry : cascadeSeq (Finset.univ.image g) (1/8) n = (9 : ℝ)/8" (:37) makes T n and 9/8 equal, the goal is closed by "rw [entry, h1, h2, h3]" (:81), so the supplied tuple is literally the paid producer's, and the wording is verbatim what the codex brief itself prescribed ("written for the canonical sequence: 9/8 < T (n+1), T (n+1) < 11/8, …", ZCodeBriefCodexAnchorWindow2026_12_04_v2.txt:16). Recorded for scope honesty only: every OTHER 9/8 occurrence of the paid conclusion IS transported to T n (InWay v1 (T n) :42, IsMove ds (T n) (T (n+1)) :46, InWay v2 (T n) :53, ¬InWay v2 (T n) :55, v2*(T n) :56), so this one literal is the single place the substitution is not performed. Nothing stronger is claimed by it. |
| F2 | ZCodeTailAnchorWindowDec4V1.lean:4 | MINOR | "[P] PARTIAL: staged source, uncompiled by this worker; not accepted." | Stale-as-of-now status prose. The root has since checked the module: ZCodeTailAnchorWindowDec4V1.check_v1.json records "exit_code = 0", its axiom row lists only "propext, Classical.choice, Quot.sound" (ZCodeTailAnchorWindowDec4V1.check_v1.log:1-3), and the .olean exists on disk. Per the handover ("Old source status prose is immutable historical staging text; check records and the current ledger govern acceptance", COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt:136) the header is not wrong for its moment and must not be edited; recorded so nobody later reads the header as the current status. The module's current standing is: checked-only (exit 0), independently reviewed by this file, integration and acceptance still owed. The worker's own record_v1.json is accurate for its moment ("compiler_run": false). |

No BLOCK or MAJOR findings. The statement parity against V4 target 2 and the paid producer, the proof mechanics, the move-selection discipline, the unused guards and their disclosure, the banned-shape searches, the declaration/print census and the hash bindings all came back clean (details per question below).

## Answers to the six questions

### Q1. Every V4 target-2 clause present; six inequalities exactly the paid ones; nothing stronger

Mechanical diff. Extracting the subject statement (ZCodeTailAnchorWindowDec4V1.lean:31-57, whitespace-normalised) against V4 target 2's statement (ZCodeTailCanonicalHandoversDec4V4.lean:87-110, same treatment) gives exactly one difference:

```
17a18,20
> (9 : ℝ) / 8 < T (n+1) ∧ T (n+1) < (11 : ℝ) / 8 ∧
> T (n+1) < T (n+2) ∧ T (n+2) < (13 : ℝ) / 8 ∧
> T (n+2) < T (n+3) ∧ T (n+3) < (15 : ℝ) / 8 ∧
```

So every clause of V4 target 2 is present verbatim and in the same order: the premises "g : Fin 7 → ℝ … (pin) (ordered) (noBand) (_aboveBand) (_sixthLarge) (_threeComparable) (_twoComparable) (_lastComparable) (_topComparable) (_fourthComparable) (n) (entry …)" (:31-37 = V4 :87-93); the five distinctness clauses ":41 v1 ≠ 1 ∧ v2 ≠ 1 ∧ v3 ≠ 1 ∧ v1 ≠ v2 ∧ v3 ≠ v2"; the three activities ":42 InWay v1 (T n) ∧ InWay v2 (T (n+1)) ∧ InWay v3 (T (n+2))"; the three opening identities ":43-45 T (n+1) = nextOpening v1 (T n) ∧ T (n+2) = nextOpening v2 (T (n+1)) ∧ T (n+3) = nextOpening v3 (T (n+2))"; the three actual edges ":46-47 IsMove ds (T n) (T (n+1)) ∧ IsMove ds (T (n+1)) (T (n+2)) ∧ IsMove ds (T (n+2)) (T (n+3))"; the three anchor clearances ":51-52 ¬InWay (1 : ℝ) (T (n+1)) ∧ ¬InWay (1 : ℝ) (T (n+2)) ∧ ¬InWay (1 : ℝ) (T (n+3))"; the returned-second implication ":53 (InWay v2 (T n) → 3*v1 < v2 ∧ ¬InWay v1 (T (n+2)) ∧ v3 ≠ v1)"; and the exact third-setter split ":54-57 ((v3 ≠ v1 ∧ v3 ≠ v2) ∨ (v3 = v1 ∧ 3*v2 < v1 ∧ ¬InWay v2 (T n) ∧ ∃ K : ℤ, (K : ℝ)+19/24 < v2*(T n) ∧ v2*(T n) ≤ (K : ℝ)+7/8 ∧ |v2*(T (n+1))-((K : ℝ)+1)| < 1/8))". The only addition is the six inequalities. This confirms the record's claim ("Clause comparison against V4 passed after deleting exactly the six added inequalities", record_v1.json:37) independently.

The six against the paid producer. `second_window_forced_three_handovers` concludes, at ZCodeTailKAnchorAfterDec4V3.lean:314-316:

```
      (9 : ℝ) / 8 < V1 ∧ V1 < (11 : ℝ) / 8 ∧
      V1 < V2 ∧ V2 < (13 : ℝ) / 8 ∧
      V2 < V3 ∧ V3 < (15 : ℝ) / 8 ∧
```

with V1/V2/V3 bound as "let V1 := nextOpening v1 ((9 : ℝ) / 8)", "let V2 := nextOpening v2 V1", "let V3 := nextOpening v3 V2" (:308-310). Under the proved canonical equalities h1/h2/h3 ("cascadeSeq … (n+1) = nextOpening v1 ((9 : ℝ)/8)" :68-69, and likewise :72-73, :76-77), V1, V2, V3 are exactly T (n+1), T (n+2), T (n+3); the insertion position (between the IsMove clauses and the ¬InWay clauses) is also the paid producer's own order (:313→314-316→317). Substitution check: exact for all six, with the single literal-constant note F1 above. Nothing stronger is claimed anywhere: the proof term ":82-84 exact ⟨hn1, hn2, hn3, hn12, hn32, hw1, hw2, hw3, rfl, rfl, rfl, hm1, hm2, hm3, hlo1, hhi1, hlo2, hhi2, hlo3, hhi3, hcl1, hcl2, hcl3, hreturned, hsplit⟩" supplies every conjunct from the paid obtain (:64-67), the only freshly proved components being the three rfl identity clauses, which follow from the derived equalities h1/h2/h3; the entry hypothesis remains a hypothesis, so the theorem is conditional, not a reachability claim. The docstring ":30 All six strict inequalities are the paid producer's conclusions." is accurate. This closes V4-review finding F1 and matches Common45's stated intention ("they belong in a later version", IntegratedNativeResultsV45.lean:13). VERDICT: exact scope, nothing dropped (see F1 for the one literal-constant note), nothing stronger.

### Q2. Move discipline (contract rule 8)

- No IsMove premise exists in the statement (the diff above shows the premise block is byte-identical to V4 target 2, which supplies none). All three moves enter through path (b): they are bound from the paid producer at :64-67 and applied at "second_window_forced_three_handovers hno2 hmin" (:67), whose paid proof obtains each move from "actual_step_at_no_second_clear hno2 …" (ZCodeTailKAnchorAfterDec4V3.lean:324-325, :340, :355), which in turn is "rcases step_or_lonely ds P with hl | hstep" (ZCodeTailKAnchorAfterDec4V3.lean:241). `step_or_lonely` (ZCodeTailKOneActiveDec4CoreV2.lean:140-141) is "theorem step_or_lonely (ds : Finset ℝ) (P : ℝ) : / LonelyAt ds P ∨ ∃ q ∈ ds, InWay q P ∧ IsMove ds P (nextOpening q P)" — the paid ACTIVE-reader maximum-opening criterion, derived from the framework's actual step "isMove_step" (Fresh/Cascade.lean:268). That is contract rule 8 path (b) at the paid lemma's exact statement.
- Disclosure: ":7-9 All three moves are derived through the paid ACTIVE-reader maximum-opening criterion in second_window_forced_three_handovers, with NoSecondClear supplied by saved_noBand_supplies_second_clear_exclusion. No IsMove premise is supplied." — accurate.
- No move is selected from an opening identity. Inside the paid producer, opening identities (own_opening_phase) are used only to derive the inequality bounds (e.g. ZCodeTailKAnchorAfterDec4V3.lean:330, :345, :360), never to choose v1/v2/v3; selection is always `step_or_lonely`. In the subject, the entry hypothesis ":37 (n : ℕ) (entry : cascadeSeq (Finset.univ.image g) (1/8) n = (9 : ℝ)/8)" identifies an instant and selects nothing; h1/h2/h3 (:68-79) identify already-selected paid moves with the canonical steps via isMove_unique (identification, not selection). VERDICT: compliant.

### Q3. isMove_unique and cascadeSeq_isMove at the lemma's exact hypotheses

Framework statements verified at the pinned dependency (LonelyRunnerFresh/Fresh/Cascade.lean, sha 12651793…, the check record's canonical dependency):

- ":237 theorem isMove_unique {ds : Finset ℝ} {t t₁ t₂ : ℝ} (h₁ : IsMove ds t t₁) (h₂ : IsMove ds t t₂) : t₁ = t₂"
- ":280-281 theorem cascadeSeq_isMove (ds : Finset ℝ) (t₀ : ℝ) (n : ℕ) : / IsMove ds (cascadeSeq ds t₀ n) (cascadeSeq ds t₀ (n + 1))"

Subject uses, all three of the same shape:
- h1 :68-71: "apply isMove_unique (t := (9 : ℝ)/8) _ hm1 / simpa only [entry] using cascadeSeq_isMove (Finset.univ.image g) (1/8) n" — both arguments are IsMove from the SAME source t = 9/8: h₂ = hm1 (paid, "IsMove ds ((9 : ℝ) / 8) V1", V3:313) and h₁ = cascadeSeq_isMove at n, with entry rewriting the source "cascadeSeq … n" to 9/8. Exact.
- h2 :72-75: source t := nextOpening v1 ((9 : ℝ)/8); h₁ = cascadeSeq_isMove at (n+1) rewritten by h1; h₂ = hm2 (paid, IsMove ds V1 V2). Exact.
- h3 :76-79: source t := nextOpening v2 (nextOpening v1 ((9 : ℝ)/8)); h₁ = cascadeSeq_isMove at (n+2) rewritten by h2; h₂ = hm3 (paid, IsMove ds V2 V3). Exact.

Each application instantiates `isMove_unique` with both moves sharing one source instant, and each `cascadeSeq_isMove` is used at its literal statement (ds = Finset.univ.image g, t₀ = 1/8, n, n+1, n+2). This is the inlined version of V4's `canonical_three_edges` (V4 :30-44), whose pattern the V4 review already cleared; the check (exit 0) confirms the kernel accepted the terms. VERDICT: every use is at the lemma's exact hypotheses.

### Q4. The seven comparable guards: unused, and disclosed

The seven premises are ":33 (_aboveBand : 51 < g 6) (_sixthLarge : 17 < g 5)", ":34 (_threeComparable : g 4 < (25/3 : ℝ) * g 3)", ":35 (_twoComparable : g 5 < 6 * g 4) (_lastComparable : g 6 < 7 * g 5)", ":36 (_topComparable : g 6 < 27 * g 4) (_fourthComparable : g 6 < 75 * g 3)". None of the seven names appears anywhere in the proof body :58-84; the proof uses only pin/ordered (to derive hmin :59-62), noBand (via the paid exclusion :63), entry, and the paid producer plus the two framework lemmas. The paid producer indeed needs only hno2 and hmin (V3:304-306). Disclosure is explicit: ":14 The seven numerical guards are retained from V4; the proof does not use them." The guards are exactly the target note's residual family ("Below `Residual g` is NOTE SHORTHAND for these eight fields …", ZCodeComparableTailTarget2026_12_04_v1.md:44), retained so the statement stays premise-identical to V4 target 2 for drop-in composition. As in the V4 review's F2: this makes the theorem narrower than the paid producers' input class (pin/order/noBand alone), which is the note's own residual scope and is disclosed; nobody can read it as wider than it is. VERDICT: unused and disclosed.

### Q5. Banned shapes (contract rules 7, 9 and 13) — searches and returns

All searches on the subject file ZCodeTailAnchorWindowDec4V1.lean (`grep` exit 1 = no match):

1. Import-keyword lines (the canonical checker reads every such line as an import; codex brief :19):
   `grep -nE "^[[:space:]]*import" ZCodeTailAnchorWindowDec4V1.lean`
   → `1:import IntegratedNativeResultsV45` — exactly one hit, and it is the paid common import the codex brief names (":6 PAID: D/IntegratedNativeResultsV45.lean"). No header line begins with the import keyword.
2. Rule-7 shape tokens:
   `grep -inE "density|coverage|supply|demand|floor|clock|budget|termination|recurrence|window.?floor|\bcap\b|\bcaps\b|uniform" ZCodeTailAnchorWindowDec4V1.lean`
   → two hits: ":13 the paid conclusion; no handover algebra, cap or window-floor argument is added." and ":19 and time rescaling. This module does not supply that join, universal entry". Both are NEGATIVE disclosures in the header comment (the file says these arguments are NOT added and this join is NOT supplied); neither shape is present or used. No density, coverage, supply-demand, recurrence, window floor, clock, budget, cap or uniformity object appears in the code.
3. Rule-9 stationary-runner vocabulary:
   `grep -inE "stationar|stopped|freeze|frozen|speed.?0|zero.?speed|at rest" ZCodeTailAnchorWindowDec4V1.lean`
   → one hit: ":21 stationary-runner or literature result supplies a proof step here." — the tail of the disclaimer "No fewer-runner, stationary-runner or literature result supplies a proof step here." Reader 1 appears only as the normalized anchor reading; the header states ":16 Normalized 1 is the smallest disparity reading." and never describes or uses it as a stopped runner. Normalized-reading ties are not excluded anywhere (consistent with contract rule 9; the paid producer's V3:313 retains ties).
4. Rule-13 fewer-runner / literature markers:
   `grep -inE "NStar|append|clear_six|clear_seven|Barajas|Serra|literature|template|small_n|five runners|six runners|seven runners|order [3-7]|classical" ZCodeTailAnchorWindowDec4V1.lean`
   → one hit: ":21 … literature result supplies a proof step here." (same disclaimer). The only finiteness is `Fin 7 → ℝ`, the programme's own paid normalized-disparity carrier: per the target note, "disparitySet v k is the finite image of the seven absolute speed differences from subject k" of an eight-runner arrangement `v : Fin 8 → ℝ` (ZCodeComparableTailTarget2026_12_04_v1.md:12,18), inherited unchanged from V4 target 2 and the paid producer. The cited producers (ZCodeTailKAnchorAfterDec4V3, with its parents ZCodeTailKOneActiveDec4CoreV2, TailThirdHandoverV2, ComparableTailFirstMovesV1) are checked n=8-programme modules reached from the common import (chain verified below); no lower-order or literature result is cited as support.
5. Rule-6 engineering bans (no sorry, admit, native_decide, new axiom):
   `grep -inE "sorry|admit|native_decide|\baxiom\b|@\[implemented\]|decide" ZCodeTailAnchorWindowDec4V1.lean` → no match (exit 1). Independently, `grep -c "sorry" ZCodeTailAnchorWindowDec4V1.check_v1.json` → 0.
6. Rule-10 overclaim vocabulary:
   `grep -inE "complete|closed|full mechanism|eventual|universal reach|repeat rule|every arrangement|all arrangements" ZCodeTailAnchorWindowDec4V1.lean`
   → one hit: ":20 reachability, later continuation or eventual isolation. No fewer-runner," — the middle of the disclaimer "This module does not supply that join, universal entry reachability, later continuation or eventual isolation." A disclaimer, not an overclaim; consistent with the entry hypothesis being conditional (:37) and with the target note's row-2 warning "This does not imply a repeat rule or eventual isolation." (note :93). The header grades itself ":4 [P] PARTIAL" per rule 18.
7. Rule-5 floats:
   `grep -nE "[0-9]+\.[0-9]|[0-9]\.[0-9]|Float|float" ZCodeTailAnchorWindowDec4V1.lean` → no match (exit 1). All literals are exact rationals (1/8, 9/8, 11/8, 13/8, 15/8, 19/24, 7/8, 51, 17, 25/3, 6, 7, 27, 75).

VERDICT: no banned shape found.

### Q6. Declarations against print lines, and the axioms printed

Census: `grep -nE "^(private )?(theorem|lemma|def|abbrev|instance|structure|inductive|example)|#print axioms|^end |^namespace |^open " ZCodeTailAnchorWindowDec4V1.lean` → exactly one declaration ":31 theorem canonical_anchor_three_handovers (g : Fin 7 → ℝ)" with its own immediately following print line ":85 #print axioms canonical_anchor_three_handovers"; no private helper, so contract rule 6 (every theorem, lemma and private helper ends with its own `#print axioms` line) is met with a 1:1 match. Namespace ":23 namespace N8Review.ZCodeTailAnchorWindowDec4V1" matches the file/module version (no V4-style namespace divergence), and ":24-26 open Fresh Fresh.Cascade / open N8Review.ComparableTailFirstMoves / open N8Review.ZCodeTailKAnchorAfterDec4V3" are all in the transitive import closure (chain: subject :1 → IntegratedNativeResultsV45:1-2 → IntegratedNativeResultsV44:4 `import ZCodeTailKAnchorAfterDec4V3` → ZCodeTailKAnchorAfterDec4V3:1-3 → ZCodeTailKOneActiveDec4CoreV2:1-3 `import Fresh.Cascade / import Fresh.Localisation / import ComparableTailFirstMovesV1` and `import TailThirdHandoverV2`).

Axioms printed (ZCodeTailAnchorWindowDec4V1.check_v1.log:1-3): "'N8Review.ZCodeTailAnchorWindowDec4V1.canonical_anchor_three_handovers' depends on axioms: [propext, Classical.choice, Quot.sound]" — exactly the standard three, inside the allowed set; no sorryAx, no computational axiom. The check record lists exactly one axiom row for exactly this declaration, "exit_code = 0", and binds source/log/output by sha256, all three of which match my independent shasum of the .lean, .check_v1.log and .olean on disk (hashes below). Its report_dependencies rows for the paid chain match my on-disk hashes too (ZCodeTailKAnchorAfterDec4V3 f809911f…, ZCodeTailCanonicalHandoversDec4V4 fcf36d52…, ComparableTailFirstMovesV1 d2c6be51…, TailThirdHandoverV2 11381f14…, ZCodeTailKOneActiveDec4CoreV2 f7f969d4…), and its canonical dependency Fresh.Cascade 12651793… matches LonelyRunnerFresh/Fresh/Cascade.lean on disk. VERDICT: complete and within scope; the module's standing is checked-only plus this review — integration and acceptance remain owed.

## Provenance checks performed

- Mechanical statement diff subject vs V4 target 2: only the three inserted inequality lines (shown under Q1). Confirms both "all six paid inequalities carried" and "Every other clause is retained" (subject :5-6).
- Import chain from the subject's single import to every opened namespace verified by reading the import lines quoted under Q6.
- The paid theorem is used at its exact statement: inputs supplied are exactly "(hno2 : NoSecondClear ds) (hmin : ∀ u ∈ ds, (1 : ℝ) ≤ u)" (V3:305-306) with ds := Finset.univ.image g; hno2 comes from the paid "saved_noBand_supplies_second_clear_exclusion g noBand" (V3:57-59) and hmin is derived from pin+ordered exactly as in V4 :112-115 and V3's own consumer :484-487. No premise invented; the record's "missing_mathematical_premises": [] is correct.
- The target note's hash matches the value recorded in the V4 review (e06b3cba…); the V4 source hash matches the V4 review's record (fcf36d52…); the paid V3 source hash matches the V3 check record's binding and this check record's report_dependencies (f809911f…).
- The review target file ZCodeReviewAnchorWindowV1_2026_12_04_v1.md did not exist before this write (ls: No such file or directory); no other file was created, modified or deleted; no lean, lake, checker script or language server was run by this reviewer (check evidence read from the existing record only).

## Hashes reviewed (shasum -a 256)

Paths relative to /Users/trentpalelei/Desktop/Math Ex/reports/n8_exhaustive_audit_2026_12_01/native_mechanism_phase_2026_12_02 unless marked.

- ZCodeTailAnchorWindowDec4V1.lean — e5f2e63c3f75fba08ef41991ad881f7f79560e060ad629b9fefd9b36a176af20 (= check_v1.json source_sha256 = record_v1.json sha256)
- ZCodeTailAnchorWindowDec4V1.check_v1.json — 6fc6c33505c23435d7734857db41eb2d25625da5e33608b7a8417cc1452c96eb
- ZCodeTailAnchorWindowDec4V1.check_v1.log — c160fc4557afebea269374e529d26ce4302862e638ca6baa6ba96c629d58cc0e (= check_v1.json log_sha256)
- ZCodeTailAnchorWindowDec4V1.olean — a2aed455d109f31b93fa3a1ccb6c13150b9f6823fdc166b6df58ac3ef2a6b485 (= check_v1.json output_sha256)
- ZCodeTailAnchorWindowDec4V1.record_v1.json — 3322a7a7e939ef31497001bfb843afc9ec16ea22e50baf141abe0b2946bd3ff5
- ZCodeTailCanonicalHandoversDec4V4.lean — fcf36d5241388d1d39213f91cdb68ac83a9a84947ba91fdcfd55cdaf23a3c204 (= V4 check binding and V4 review record)
- ZCodeTailKAnchorAfterDec4V3.lean — f809911f4190a100a41788e6352be130f5c0e1dd77539c37d3eab71926a34f62 (= V3 check binding and this check record's report_dependencies)
- ZCodeTailKOneActiveDec4CoreV2.lean — f7f969d4e471eddeb46fd5a0aacb66a6183fe4eb57d86d6349a48e98084c58ef (= report_dependencies)
- ComparableTailFirstMovesV1.lean — d2c6be5199109469ce285d7f77a6ea2a0eede64e2663a5172b8758fc400c7293 (= report_dependencies)
- TailThirdHandoverV2.lean — 11381f148dde5ad936d970ff148219e7ec03e8289562fc1b0ebe6544aa0cab2e (= report_dependencies)
- IntegratedNativeResultsV45.lean — 1ecfc3deb5678764a094b8c5ab0cb55149c1cfacb7fc776e5423a3b629448742 (= report_dependencies)
- IntegratedNativeResultsV44.lean — 27ceb3e62f793843f119ace91f5b9741d8195798b58e8c7c69b82251d5527552 (= report_dependencies)
- ZCodeComparableTailTarget2026_12_04_v1.md — e06b3cbace578043559095f38d579376011b03ddc1d073f43fa3a55efea91731 (= V4 review's recorded note hash)
- ZCodeReviewCanonicalHandoversV4_2026_12_04_v1.md — 58cb2404e82d0732916dd0548a94c21000b07b3f2d23ee3719ff0ec7e6ab451a
- ZCodeBriefCodexAnchorWindow2026_12_04_v2.txt — 5352e67fa03e2b77ed82a8d4328f7869bfea4c9040e7be206f75a5c9e32e1452
- ZCodeBriefReviewAnchorWindowV1_2026_12_04_v1.txt — 31445ef06d368128e8a3d1f5527ceae87d35caa66b7e280fa407ca83578b9e7b
- ZCodeWorkerContract2026_12_04_v2.txt — adb9dbba5ac7977ef45521aaa874b68eaa4d66e0809447219fa16629c98f6e6b
- ../OWNER_FRAMEWORK_ANCHOR_v1.txt — 9407331292c02247b5d28adf063bcc3510a725eb1030afd937a3001101a5d030
- ../COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt — e9b9fff47c79a681bd370908ec329f0306b7797521170a5d395c9ca718e92145
- /Users/trentpalelei/Desktop/Math Ex/docs/n8/RULES_n8_v5.md — 62cd5b6cf837ea422f9eb9fd68f4a4b44ba8577340d70b81e4a2d3c77af62c27
- /Users/trentpalelei/Desktop/Math Ex/LonelyRunnerFresh/Fresh/Cascade.lean — 12651793fb4eb39c57641507fd874c94f32297fb8e5c9ea256a15a9ff8b2eb0f (= canonical_dependencies Fresh.Cascade)

FINAL. This means delivered, not accepted. The module is a checked, reviewed conditional canonical-transport consequence of paid results; it implies no universal entry reachability, no repeat rule, no continuation beyond T (n+3), no physical per-subject join and no eventual isolation. Integration and acceptance remain with the root.
