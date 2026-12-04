Rules: 1, 2, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 21, 22.

# ZCode root session summary, n=8, 2026-12-04, v2

The day the owner moved the n=8 report workflow from the Codex-rooted session to ZCode root. Paths are relative to the workspace. R = reports/n8_exhaustive_audit_2026_12_01. D = R/native_mechanism_phase_2026_12_02. Grades: [L] a checked Lean statement or a kernel check; [T n/N] a recorded test; [OBS] a reading; [OWED] needed and unsupplied. The owner reports of the day, each with its rules audit, are R/zcode_runs/owner_report_2026_12_04_v1 to v31.

## 1. The frontier
- [L] The last accepted common import is `IntegratedNativeResultsV46`. Searches run at 20:48 AEST:
```
$ grep -n "^import" D/IntegratedNativeResultsV44.lean D/IntegratedNativeResultsV45.lean D/IntegratedNativeResultsV46.lean
V44: import IntegratedNativeResultsV43; import TailFreshOutsiderYClearMActiveNDec4V4; import TailFreshOutsiderYClearMActiveNRawJoinDec4V4; import ZCodeTailKAnchorAfterDec4V3
V45: import IntegratedNativeResultsV44; import ZCodeTailCanonicalHandoversDec4V4
V46: import IntegratedNativeResultsV45; import ZCodeTailAnchorWindowDec4V1
$ python3 over the three check records
V44: exit 0, 19 axiom prints, axioms ['Classical.choice', 'Quot.sound', 'propext']
V45: exit 0, 2 axiom prints, axioms ['Classical.choice', 'Quot.sound', 'propext']
V46: exit 0, 1 axiom prints, axioms ['Classical.choice', 'Quot.sound', 'propext']
```
- [L] G1 and G2 are both open. Nothing accepted today is an n=8 assembly.
- [L] Common42 (six modules) and Common43 (four) were integrated before this summary's window. Record: R/native_mechanism_phase_2026_12_02/INTEGRATED_NATIVE_RESULTS_V42_VERIFICATION_2026_12_04_v1.json and the V43 file of the same form.

## 2. The handover queue
- [L] The 13 names of the handover's suspended queue are all dispositioned: six through Common42, four through Common43, three through Common44. Each has a kernel check and an independent review. Dispositions: R/ACTIVE_WORKFLOW.json, key `suspended_resume_queue_disposition`.

## 3. Credited after the reset
- [L] Common44: the fresh-y pair V4 (`TailFreshOutsiderYClearMActiveNDec4V4`, `…RawJoinDec4V4`) and `ZCodeTailKAnchorAfterDec4V3`. Reviews: `ZCodeReviewH1FreshYPairV4_2026_12_04_v1.md`, APPROVE-EXACT-SCOPE at its line 3, three MINOR; `ZCodeReviewAnchorAfterV3_2026_12_04_v1.md`, APPROVE-EXACT-SCOPE, one MINOR. All notes confirmed by the root.
- [L] Common45: `ZCodeTailCanonicalHandoversDec4V4`, by codex (source V2) with header-only root revisions. The first three handovers lie on the canonical cascade sequence, and three more follow any index with T n = 9/8. Review APPROVE-WITH-NOTES, three MINOR, confirmed.
- [L] Common46: `ZCodeTailAnchorWindowDec4V1`, by codex. Target 2 with the six paid inequalities (9/8 < T(n+1) < 11/8, T(n+1) < T(n+2) < 13/8, T(n+2) < T(n+3) < 15/8). Review APPROVE-WITH-NOTES, two MINOR, confirmed.
- [L] All three modules carry the seven comparable conditions as hypotheses the proofs do not use. They hold for every pin/order/noBand input.

## 4. The owner's steering, in order
- Codex released for unrestricted use; commit as we go; concentrate on one item and resolve it before moving on.
- "I can see you considering a stationary runner and thinking about prior proofs, you are going to corrupt things referencing other proofs known not to extend to 8 runners."
- "You seem to be burning a lot of tokens instead of delegating to codex or claude?"
- "Do it", answering the question whether to pursue the comparable family's open triple with a cascade script. The root reads it as covering that script only.
- "I don't think you need my input for a commit": a standing instruction, entered in the run record.
- [L] The framework anchor already answered the scope question: "We do not use previous proofs n=3 to 7 as part of our proof (but have re-proved these in our framework if we need it)" (R/OWNER_FRAMEWORK_ANCHOR_v1.txt).
- [L] Contract v2, D/ZCodeWorkerContract2026_12_04_v2.txt: rule 8 admits an IsMove derived through the paid criterion; rule 11 forbids inventing a mathematical premise; rule 9 says a normalized reading of 1 is a reading; rule 13 forbids a proof from fewer runners as support or as a source of steps.

## 5. The comparable tail, the concentration item
- [OWED] Codex's definition of done (D/ZCodeComparableTailTarget2026_12_04_v1.md): no smaller forcing statement was identified. Its specification is that some lonely instant exists, at some time. The displacement step is the cascade's actual step, `step` and `isMove_step`.
- [OWED] Claude's displacement note (D/claude_scratch_2026_12_04/ZCodeComparableTailForcingNote2026_12_04_v1.md): no AP or grid reference for a comparable tuple; every framework lemma about landing takes the lonely instant as a hypothesis; the comparable conditions enter nothing paid. Confirmed by the root only at six cited lemma lines.
- [OWED] The record search (D/RECORD_SEARCH_SURVIVOR_EXISTENCE_2026_12_04_v1.md): no concrete member of the family is exhibited; whether it is empty is undecided; new cascade runs are forbidden by R/ACTIVE_WORKFLOW.json:69.
- [L] Three citations of it confirmed by the root: [T 30088/30088] the largest saved landing set has 30,088 lines and largest baseline reading 15, in exact rationals, where a member needs one above 51; `BATCH2_RESULTS_v2.md:12` "The above51/residual mathematical hypotheses remain separate"; `comparable_tail_handover_v1.md:34`.
- [L] `cascadeFixes_iff_isolation` (`Fresh/Cascade.lean:430`): a subject's isolation equals the cascade's fixing, with no condition on where. `fixed_is_first_isolation` (`:415`): the fix is the first lonely instant. `TailBelow17` (`Fresh/FilterAssembly.lean:1102`), the tail premise of the canonical terminal theorem: [PROVISIONAL: covering] a reading above 49·d_min makes the cascade land in the first two windows; the premise rests on a cap and on that window bound. The instant is produced by the cascade's actual step, `step` and `isMove_step` (`Fresh/Cascade.lean:266` and `:268`). `SavedBandClearPoint`: `D/ComparableTailFirstMovesV1.lean:14`.
- [PROVISIONAL: covering] Root's reading found, with the window bound as the covering step: `TailBelow17` asks a lonely instant in the first two windows for every disparity set above 49·d_min; for the comparable family, which has none there by definition, that is the family's emptiness; that is stronger than an isolation; `ACTUAL_REMAINING_WORK_v3.md:23` adds no fixed time window as a condition of n=8.
- [OWED] Codex's reading, unverified: the separated results give a lonely instant at arbitrary time, not a landing in the first two windows.
- The family's rule-22 triple: (i) seven conditions on the readings and no clear instant in the first two windows [PROVISIONAL: covering]; (ii) what forces its members or their absence: NOT UNDERSTOOD; (iii) same mechanism or different: NOT UNDERSTOOD.
- Under rule 22, the tuple (1,2,4,6,10,20,80): (i) it satisfies all seven conditions; (ii) the seven inequalities evaluated directly, an exact check; (iii) a membership fact, not a cascade outcome. Whether it has a clear instant is NOT UNDERSTOOD.
- [L] The study that is the rule-22 artifact is running on codex since 20:40 AEST (brief D/ZCodeBriefCodexComparableFamilyStudy2026_12_04_v4.txt, rules audit clean; directory R/comparable_family_study_2026_12_04/). Its design: the exact test of `SavedBandClearPoint` as the closed complement of the in-the-way interval families inside [1,7] ∪ [9,15]; the cascade from 1/8 exactly, with setters and the fixing instant; the cascade as the check of the test; every integer tuple with g4 ≤ 60 and every half-integer tuple with h4 ≤ 60; a skip only by an exhibited clear instant.
- [OWED] On delivery: an independent review of the script against the Lean definitions, before any of it is relied on.

## 6. The Codex goal text and structural workflow audit
- Useful. Its first two findings were defects of the root's own work: two live states that disagreed, and a contract clause that forbade what the framework does.
- W01 adopted before the owner's rule-21 ruling: one run record, R/ZCODE_CURRENT_RUN.json, published by a generation-checked publisher with byte snapshots; the snapshots restore the two ledgers if it is struck.
- W02 adopted: contract v2, rules 8 and 11.
- W03 adopted: build, correctness review, frame review and integration recorded separately in the V44 to V46 records.
- W04 partly: the generation check refused a stale fragment. No compiler lock while there is one controller.
- W05 adopted: a verdict evaluator with fixtures and a replay.
- W06 adopted through W01. W07 recorded. W08: each packet names the antecedent it discharges. W09 adopted before the owner's rule-21 ruling: a run sheet generated from the record. W10: gates carry an explicit status.
- [OWED] Rule 21, the owner's ruling: whether the run record and the run sheet stay.

## 7. Tooling adopted
- [L] R/ZCODE_TOOLING_ADOPTION_2026_12_04_v1.json: the verdict evaluator v3, the manifest builder v5 and the pre-flight lint, with hashes. The evaluator's verdict is the verdict of record; the short-name runner only launches the canonical checker.
- [T 56/56] The fixtures of codex's round 3, in a clean copy. The reviewer's probes: an `error:` line at exit 0 is FAIL and names the line; a manifest without a kind is EVALUATOR_ERROR; the control passes.
- [L] The publisher v3 refuses an undeclared key and a stale generation. The consistency check v2 passes on the live record, generation 14.

## 8. The root's errors today, each corrected, each in snapshots
- A misspelled ledger key, caught by the consistency check on its first run.
- A fragment meant as a refusal test, run against the live record. It published.
- Objects placed where the record's schema has ids; the run sheet stayed a generation behind.
- The ledgers' frontier field merged under the wrong key; the consistency check refused the publication.
- A fixture harness whose negative cases did not run; reported as if they had, then corrected.
- Two header-only versions of codex's module: the root removed a word and not the keyword. Under rule 22: (i) a header line beginning with the import keyword; (ii) the canonical checker reads every such line as an import; (iii) one fault, repeated by the root, different from the queue runner's parsing fault.
- Line numbers cited from the wrong file version in a reply.
- Three incomplete copies before the evaluator's probes and fixtures ran clean.
- Drafts refused by the rules audit: a research brief that posed the core as termination and as a move count; a run proposed before the record was searched; a prune that established a clear instant by covering.

## 9. Open
- Owner decisions: the tail target, the canonical premise as it stands or isolation at arbitrary time; rule 21 on the run record and the run sheet; the cap-49 gate, a certifier run that rests on a cap and has not been run.
- Owed gates: the Claude rules-auditor re-check of owner reports v5 to v7 and of two substitute-audited briefs; an independent review of Claude's note and of the record search before either is built on.
- In flight: the comparable-family study.
- Paused by the concentration: Root50 drafting, further tail words, the closed-domain classification, band residue.

## 10. Commits, none pushed
- aed2a367, 7c6bcf52, d92b8f75, a7370540, 247e41ba, e1e5285c, e905c387, ac0aa53e, ad5d992a, 2a83f788, on branch n8-fresh-2026-11, all under R/.
