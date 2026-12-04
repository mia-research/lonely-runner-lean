APPROVE-WITH-NOTES

Independent fresh-context review — ZCodeTailCanonicalHandoversDec4V4.lean, correctness and framework frame.
Reviewer: separate review agent, no repair, no compile, no checker run; read/search/hash only.
Date: 2026-12-04. Brief: ZCodeBriefReviewCanonicalHandoversV4_2026_12_04_v1.txt (rules 1, 6, 7, 8, 9, 13, 15, 16, 18, 22).
Read in full first: ZCodeWorkerContract2026_12_04_v2.txt and the three frame files it names (OWNER_FRAMEWORK_ANCHOR_v1.txt, docs/n8/RULES_n8_v5.md, COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt), then the task brief ZCodeBriefCodexTailCanonicalHandovers2026_12_04_v3.txt and ZCodeComparableTailTarget2026_12_04_v1.md, then the subject, its check record and log, and the paid sources it cites (TailThirdHandoverV2.lean, ZCodeTailKAnchorAfterDec4V3.lean, ComparableTailFirstMovesV1.lean, LonelyRunnerFresh/Fresh/Cascade.lean).

Counts: BLOCK 0, MAJOR 0, MINOR 3.

## Findings

| id | file:line | severity | verbatim quote | why |
|---|---|---|---|---|
| F1 | ZCodeTailCanonicalHandoversDec4V4.lean:96-110 (vs ZCodeTailKAnchorAfterDec4V3.lean:314-316) | MINOR | paid conclusion carries "(9 : ℝ) / 8 < V1 ∧ V1 < (11 : ℝ) / 8 ∧ / V1 < V2 ∧ V2 < (13 : ℝ) / 8 ∧ / V2 < V3 ∧ V3 < (15 : ℝ) / 8 ∧" | Target 2's conclusion omits the six shifted-window inequalities the paid `second_window_forced_three_handovers` proves. Every clause the note's section-5 row 2 and the codex brief require (successive openings, actual edges, exact shifted third-setter split, no old-reader clearance assumed) IS present verbatim, so nothing stronger is claimed and nothing false; but compared clause-by-clause with the paid conclusion the delivered statement is strictly weaker than what the paid producer supports. The header does not mention this omission. No repair requested; recorded for scope honesty. |
| F2 | ZCodeTailCanonicalHandoversDec4V4.lean:15-16 (statements at :53-56 and :89-92) | MINOR | "The seven numerical guards below are exactly the note's residual guards;
the paid producers need only pin/order/noBand, so those guards are unused." | The seven guards appear as premises (`_aboveBand`, `_sixthLarge`, `_threeComparable`, `_twoComparable`, `_lastComparable`, `_topComparable`, `_fourthComparable`) that neither proof uses, so each theorem is narrower (applies to fewer g) than the paid input class pin/order/noBand alone. This is the note's own residual family, the header discloses the non-use explicitly, and no statement looks wider than it is. Accepted as faithful to the note's scope; recorded so nobody later reads these theorems as exhausting the paid producers' domain. |
| F3 | ZCodeTailCanonicalHandoversDec4V4.lean:21 (header :12-13) | MINOR | "namespace N8Review.ZCodeTailCanonicalHandoversDec4V1" with header "The requested V1 namespace is retained as the API;
Use this file instead of the V1 draft, never both." | The namespace version (V1) diverges from the file/module version (V4). The check record binds by file hash (its private-theorem row is mangled `_private.ZCodeTailCanonicalHandoversDec4V4.0.N8Review.ZCodeTailCanonicalHandoversDec4V1.canonical_three_edges`), so acceptance is unambiguous, and the header gives the no-double-import instruction. Recorded because importing the scratch V1 draft and V4 together would collide inside this namespace; the instruction must keep holding. |

No BLOCK or MAJOR findings. The statement bodies, the proof mechanics against the paid sources, the move-selection discipline, the banned-shape searches, the declaration/print census and the hash bindings all came back clean (details per question below).

## Answers to the six questions

### Q1. Scope of each theorem against the paid conclusions — nothing dropped, nothing stronger

Paid source 1, `normalized_tail_third_handover`, TailThirdHandoverV2.lean:135:
"(pin : g 0=1) (ordered : Monotone g) (noBand : ¬ SavedBandClearPoint g)" with conclusion (TailThirdHandoverV2.lean:141-148) "b≠c ∧ InWay b (1/8) ∧ InWay c B ∧ InWay e C ∧ / IsMove ds (1/8) B ∧ IsMove ds B C ∧ IsMove ds C (nextOpening e C) ∧ / e≠c ∧ / (InWay c (1/8) → 3*b<c ∧ ¬ InWay b C ∧ e≠b) ∧ / ((e≠b ∧ e≠c) ∨ (e=b ∧ 3*c<b ∧ ¬ InWay c (1/8) ∧ / ∃ K : ℤ, (K : ℝ)+19/24<c*(1/8) ∧ c*(1/8)≤(K : ℝ)+7/8 ∧ / |c*B-((K : ℝ)+1)|<1/8))".

`canonical_initial_three_handovers` (subject :51-69) reproduces every one of those clauses under the canonical substitutions T 0 = 1/8 (paid `cascadeSeq_zero`, Cascade.lean:276), T 1 = B, T 2 = C, T 3 = nextOpening e C: see :60-69, e.g. "IsMove ds (T 0) (T 1) ∧ IsMove ds (T 1) (T 2) ∧ IsMove ds (T 2) (T 3) ∧" and the split at :65-69 "(InWay c (T 0) → 3*b < c ∧ ¬InWay b (T 2) ∧ e ≠ b) ∧ / ((e ≠ b ∧ e ≠ c) ∨ / (e = b ∧ 3*c < b ∧ ¬InWay c (T 0) ∧ / ∃ K : ℤ, (K : ℝ)+19/24 < c*(T 0) ∧ c*(T 0) ≤ (K : ℝ)+7/8 ∧ / |c*(T 1)-((K : ℝ)+1)| < 1/8)". The three added clauses "T 1 = nextOpening b (T 0) ∧ T 2 = nextOpening c (T 1) ∧ T 3 = nextOpening e (T 2)" (:61-62) go beyond the paid conclusion's literal clauses but are exactly what the codex brief (:45) and the note's section-5 row 1 demand, and they are consequences of the paid conclusion plus paid `isMove_unique`/`cascadeSeq_isMove` (the brief itself sanctions this: "The sequence's edges are those steps (`cascadeSeq`, `cascadeSeq_isMove`)"). So target 1: nothing dropped, nothing stronger than paid+framework. VERDICT: exact.

Paid source 2, `second_window_forced_three_handovers`, ZCodeTailKAnchorAfterDec4V3.lean:304, inputs "(hno2 : NoSecondClear ds) (hmin : ∀ u ∈ ds, (1 : ℝ) ≤ u)". `canonical_anchor_three_handovers` (subject :87-110) takes only the family plus "(n : ℕ) (entry : cascadeSeq (Finset.univ.image g) (1/8) n = (9 : ℝ)/8)" (:93-94) and derives `hno2` via the paid `saved_noBand_supplies_second_clear_exclusion` (:116) and `hmin` from pin+ordered (:112-115) — no invented premises, and the note's "no assumption that old readers are clear at Tₙ" holds: the only entry hypothesis is the conditional instant identity, and "(InWay v2 (T n) → ...)" (:106) is an implication conclusion, not an assumption. All target-required clauses are present verbatim (shifted split at :106-109). The sole clause-level discrepancy is finding F1: the six window inequalities of ZCodeTailKAnchorAfterDec4V3.lean:314-316 are omitted, so the theorem is weaker than the paid producer's conclusion while matching the target spec. VERDICT: at the target's scope, nothing stronger claimed; see F1.

### Q2. Move discipline (contract rule 8)

- `canonical_three_edges` (subject :30-44): explicit IsMove premises kept as supplied — "(hm1 : IsMove ds A B) (hm2 : IsMove ds B C) (hm3 : IsMove ds C D)" (:32), disclosed at :27-29: "each of its three moves is an explicit / IsMove premise, kept as supplied."
- `canonical_initial_three_handovers`: no IsMove premise; all three edges come from the paid criterion — the obtain at :71-72 binds "hm1, hm2, hm3" from `normalized_tail_third_handover`, whose paid proof derives them from `normalized_tail_forced_two_handovers` and the framework actual step (TailThirdHandoverV2.lean:161: "rcases isMove_step ds C with h | ⟨e,he,hwe,heq,hmax⟩"), i.e. the ACTIVE-reader maximum-opening criterion. Disclosed at :47-49: "Each of T0→T1, T1→T2, T2→T3 is derived through the paid / ACTIVE-reader maximum-opening criterion in normalized_tail_third_handover. / There is no supplied IsMove premise."
- `canonical_anchor_three_handovers`: edges from `second_window_forced_three_handovers`, whose paid proof uses `actual_step_at_no_second_clear` (ZCodeTailKAnchorAfterDec4V3.lean:234) over "rcases step_or_lonely ds P with hl | hstep" (:241) — again the paid active-reader step. Disclosed at :82-86: "Each of Tn→T(n+1), T(n+1)→T(n+2), T(n+2)→T(n+3) is / derived through the paid ACTIVE-reader maximum criterion in / second_window_forced_three_handovers ... No IsMove premise or clearance of old readers at Tn is supplied."
- No move is selected from an opening identity. The identities `T (n+1) = nextOpening ...` appear only as conclusions, established by `isMove_unique` after the IsMove facts are in hand; the entry hypothesis "cascadeSeq ... n = (9 : ℝ)/8" identifies an instant and never selects a move. VERDICT: compliant with rule 8.

### Q3. The seven unused guards — disclosure and apparent scope

Disclosed in the header (:15-16, quote in F2). The guards make the statements narrower than the paid producers' input class, and exactly match the note's residual family (its eight Residual fields with SavedBandClearPoint in place of BandClearPoint, note section 1); nothing looks wider than it is, and the docstrings claim no widest scope. See F2. VERDICT: disclosed; narrower-but-faithful.

### Q4. `canonical_three_edges` against the framework lemmas' exact hypotheses

`isMove_unique` (Cascade.lean:237): "(h₁ : IsMove ds t t₁) (h₂ : IsMove ds t t₂) : t₁ = t₂". `cascadeSeq_isMove` (Cascade.lean:280-281): "IsMove ds (cascadeSeq ds t₀ n) (cascadeSeq ds t₀ (n + 1))". Usage in the subject: h1 at :35-37 "apply isMove_unique (t := A) _ hm1 / simpa only [hA] using cascadeSeq_isMove ds t0 n" — `isMove_unique` is applied at the single instant A with both arguments IsMove ds A (·), the second being hm1 itself, and `cascadeSeq_isMove ds t0 n` is exactly the IsMove ds (cascadeSeq ds t0 n) (cascadeSeq ds t0 (n+1)) that `simpa only [hA]` turns into IsMove ds A (cascadeSeq ds t0 (n+1)). h2 at :38-40 and h3 at :41-43 repeat the pattern at instants B and C with `cascadeSeq_isMove ds t0 (n+1)` / `ds t0 (n+2)` rewritten by h1 / h2 respectively — exact instant matches. Both call sites instantiate the helper at its exact hypotheses: target 1 with n = 0 and "h0 := cascadeSeq_zero (Finset.univ.image g) (1/8 : ℝ)" (:73-75), target 2 with "entry" as hA (:121-122). VERDICT: every use is at the lemma's exact hypotheses.

### Q5. Banned shapes (contract rules 7, 9, 13) — searches and returns

All searches on the subject file ZCodeTailCanonicalHandoversDec4V4.lean; `grep` exit 1 means no match.

1. Imports (rule 13, what the module may build on):
   `grep -n "^import\|^ *import" ZCodeTailCanonicalHandoversDec4V4.lean`
   → `1:import IntegratedNativeResultsV44` — only the paid common import named by the codex brief (:8).
2. Rule-7 shape tokens:
   `grep -inE "density|coverage|supply|demand|floor|clock|budget|termination|recurrence|window.?floor" ZCodeTailCanonicalHandoversDec4V4.lean`
   → one hit: `11:canonical equalities in the goal before supplying the paid proof tuple.` The match is the word "supplying" inside the header's description of how the paid proof tuple is provided; no supply-demand existence shape is present or used.
3. Caps:
   `grep -inE "\bcap\b|\bcaps\b" ZCodeTailCanonicalHandoversDec4V4.lean` → no match.
4. Rule-9 stationary-runner vocabulary:
   `grep -inE "stationar|stopped|freeze|frozen|speed.?0|zero.?speed" ZCodeTailCanonicalHandoversDec4V4.lean` → no match. Reader 1 appears only as the normalized d_min reading (paid usage); the header states "Normalized 1 is the smallest disparity reading." (:17) and the physical-join disclaimer at :17-19.
5. Rule-13 fewer-runner / literature markers:
   `grep -inE "NStar|append|clear_six|clear_seven|Barajas|Serra|literature|small_n|five runners|six runners|seven runners|order [3-7]" ZCodeTailCanonicalHandoversDec4V4.lean` → no match. The only finiteness is `Fin 7 → ℝ`, the programme's own paid normalized-disparity representation used by the cited paid theorems; the cited producers (TailThirdHandoverV2, ZCodeTailKAnchorAfterDec4V3) are checked n=8-programme modules reached from the common import (codex brief search (b)).
6. Rule 6/engineering bans:
   `grep -inE "sorry|admit|native_decide|\baxiom\b" ZCodeTailCanonicalHandoversDec4V4.lean` → no match.
7. Rule 10 overclaim vocabulary:
   `grep -inE "complete|closed|full mechanism|terminat|eventual|universal reach" ZCodeTailCanonicalHandoversDec4V4.lean`
   → one hit: `86:Tn=9/8 is conditional and does not assert universal reachability. -/` — a disclaimer, not an overclaim; consistent with the entry hypothesis being conditional (:93).
8. Rule 5 floats:
   `grep -nE "[0-9]+\.[0-9]|[0-9]\.[0-9]|Float|FloatOf" ZCodeTailCanonicalHandoversDec4V4.lean` → no match; all literals are exact rationals.

VERDICT: no banned shape found.

### Q6. Declarations against print lines and axioms

Declaration census: `grep -nE "^(private )?(theorem|lemma|def|abbrev|instance|structure|inductive|example)|#print axioms" ZCodeTailCanonicalHandoversDec4V4.lean` → exactly three declarations, each immediately followed by its own print line: ":30 private theorem canonical_three_edges" / ":45 #print axioms canonical_three_edges"; ":51 theorem canonical_initial_three_handovers" / ":80 #print axioms canonical_initial_three_handovers"; ":87 theorem canonical_anchor_three_handovers" / ":127 #print axioms canonical_anchor_three_handovers". The check record (exit_code 0) lists exactly these three axiom rows, all "propext, Classical.choice, Quot.sound" — inside the allowed set; no sorryAx. The record's source_sha256, log_sha256 and output_sha256 match my independent shasum of the .lean, the .check_v1.log and the .olean on disk (see hashes below). VERDICT: complete and within scope.

## Provenance checks performed

- V2→V4: extracted both files from the line "namespace N8Review.ZCodeTailCanonicalHandoversDec4V1" to the end and diffed: identical. The full-file diff shows only the V4 header note added (:5-9) and one header line reworded (V2: "import this V2 file instead of the V1 draft, never both." → V4: "Use this file instead of the V1 draft, never both.") — confirming both the header-only reword story and the original checker fault (V2's header line began with the word `import`). Matches the review brief's provenance paragraph.
- The note's hash matches the codex brief's stated sha256 e06b3cbace578043559095f38d579376011b03ddc1d073f43fa3a55efea91731.
- Paid sources hashed on disk match the record's dependency hashes: TailThirdHandoverV2.lean 11381f14…, ZCodeTailKAnchorAfterDec4V3.lean f809911f…, ComparableTailFirstMovesV1.lean d2c6be51…, IntegratedNativeResultsV44.lean 27ceb3e6…, Fresh/Cascade.lean 12651793… (canonical dependency).
- The review target file did not exist before this write (checked); no other file was created, modified or deleted; no lean/lake/checker/language server was run.

## Hashes reviewed (shasum -a 256)

- ZCodeTailCanonicalHandoversDec4V4.lean — fcf36d5241388d1d39213f91cdb68ac83a9a84947ba91fdcfd55cdaf23a3c204 (= record source_sha256)
- ZCodeTailCanonicalHandoversDec4V4.check_v1.json — cadb5fac025a249d54a6d8477fa36cfcf7f85bd3e3a34c4b57deb770de5088c7
- ZCodeTailCanonicalHandoversDec4V4.check_v1.log — e8459d8555fb053292993c5ac6a095313fbddd9821a6484bed26c4c25b57caeb (= record log_sha256)
- ZCodeTailCanonicalHandoversDec4V4.olean — 365f675ff606baa4858f4e51b0bcf7ebb561bcad94c35b8f81414b51b60acc59 (= record output_sha256)
- ZCodeTailCanonicalHandoversDec4V2.lean — dbcba5d6e9c121246bd0cfc6d256e43e02585dad6a2e6814852b45ee08251ab4 (= V2 record sha256)
- ZCodeTailCanonicalHandoversDec4V3.lean — c5674367328843f111ccb0a979beaa1c3c2a3b705d009852929fe4e1a607ef4f
- TailThirdHandoverV2.lean — 11381f148dde5ad936d970ff148219e7ec03e8289562fc1b0ebe6544aa0cab2e
- ZCodeTailKAnchorAfterDec4V3.lean — f809911f4190a100a41788e6352be130f5c0e1dd77539c37d3eab71926a34f62
- ComparableTailFirstMovesV1.lean — d2c6be5199109469ce285d7f77a6ea2a0eede64e2663a5172b8758fc400c7293
- IntegratedNativeResultsV44.lean — 27ceb3e62f793843f119ace91f5b9741d8195798b58e8c7c69b82251d5527552
- LonelyRunnerFresh/Fresh/Cascade.lean — 12651793fb4eb39c57641507fd874c94f32297fb8e5c9ea256a15a9ff8b2eb0f
- ZCodeComparableTailTarget2026_12_04_v1.md — e06b3cbace578043559095f38d579376011b03ddc1d073f43fa3a55efea91731
- ZCodeBriefCodexTailCanonicalHandovers2026_12_04_v3.txt — ac18f8cca7d3980b8d938cf9900b58e0d32d56ebf5f7e0b5ccae7a047e561bba
- ZCodeWorkerContract2026_12_04_v2.txt — adb9dbba5ac7977ef45521aaa874b68eaa4d66e0809447219fa16629c98f6e6b
- ZCodeBriefReviewCanonicalHandoversV4_2026_12_04_v1.txt — 1bcf60ba28f9fabfcb8a976af119b7198d1a1c6ebfd0f61bd467064a461b855a
- OWNER_FRAMEWORK_ANCHOR_v1.txt — 9407331292c02247b5d28adf063bcc3510a725eb1030afd937a3001101a5d030
- COMPREHENSIVE_HANDOVER_2026_12_04_v13.txt — e9b9fff47c79a681bd370908ec329f0306b7797521170a5d395c9ca718e92145
- docs/n8/RULES_n8_v5.md — 62cd5b6cf837ea422f9eb9fd68f4a4b44ba8577340d70b81e4a2d3c77af62c27

All paths above are relative to /Users/trentpalelei/Desktop/Math Ex/reports/n8_exhaustive_audit_2026_12_01/native_mechanism_phase_2026_12_02 unless otherwise shown.

FINAL. This means delivered, not accepted. The module remains staged-for-integration, not a completed or closed mechanism; targets 1-2 are assembly consequences of the paid producers and imply no repeat rule, no eventual isolation, and no universal physical join.
