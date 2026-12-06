# MECHANISM_MAP_v6 — compile-diff report, v1

2026-12-06. The map's own verification ritual (v5 §11 history), run on the first draft of `MECHANISM_MAP_v6.md` before
promotion. Scope per the v6 directive: every statement in §0.5 (the description, D1–D13), §9's new items (C24–C30),
§12 (the folded register's open items) and §13 (the route ledger) — for each, (a) does the citation exist at the cited
entry, and (b) is the statement stronger than its source. Method: a citation scanner over the whole map (792 E-tokens)
checked mechanically against (i) the folded register `experiments/n8/map6/reader_01.tsv … reader_10.tsv` (413 rows,
row census re-verified: 48+54+47+41+33+68+38+26+32+26 = 413, each file's data rows + 1 header) and (ii) the log
`docs/n8/RUNNING_LOG_order8_v1.md` (968 `## E` headers plus the two range headers `## E156–E158`, `## E164–E166`);
then every register row cited by §0.5 pulled and the clause statement compared against the row's finding/grade/open
columns; the route-ledger and post-register items read directly in the log.

## Headline counts

| quantity | count |
|---|---|
| citation tokens scanned (whole map) | **792** |
| tokens in the pass's scope (§0.5 + §9 + §12 + §13) | **555** (242 + 63 + 208 + 42) |
| distinct entries cited by §0.5 | 178 (of which 17 are pre-register log entries: E282/E289/E290/E326-era, E431, E606–E623 and the like) |
| citations NOT FOUND | **0** (one scanner hit is the addendum's *filename* token `E586` in `MECHANISM_MAP_v5_ADDENDUM_E586_E623_v1.md`, not a citation; the entry exists, `### E586`, log line 14067) |
| @line-qualified tokens (e.g. `E925@19793`) | 77, all resolved exactly (register row token match, or log header line match) |
| statements found STRONGER than their source | **0** (v5's compile-diff found 12; none here — see the two watch items, both under-statements or row-ambiguous grade splits, not strengthenings) |
| corrections made during drafting | 16 (listed below; none changed a statement's mathematical content — all are citation-precision fixes) |
| grade tags upgraded | 0 |
| duplicated entry numbers in the register (the two sessions' collision) | 12: E877, E879, E880, E923, E924, E983, E988, E989, E991, E992, E993, E994 — every map citation to one of these now carries its @line except the three verbatim carries listed below |
| row-level strength comparisons performed (§0.5's D1–D13 vs the cited rows) | every register entry cited by a D clause — ~120 distinct rows pulled and compared, clause statement against finding/grade/open |
| numeric/name spot-checks made against the log where the table row truncates | 12 (all confirmed: 109,273 of 109,275 [E653]; R* ≤ 15 on both populations [E939]; about 10.887 [E976]; 96/96 [E990]; 45,451 of 49,025 [E953]; 23,802 certificates [E625]; 248,980 [E954]; 154,523 of 154,578 [E963]; 544 of the 4,726 [E1005]; `family_isolation` [E782]; `isolatedAt_eighth_mod8` [E785]; the 1.1085… cap [E954]) |
| E934's exclusion list ("no termination step, no covering step, no 9/7 move-ratio part, no multi-move word and no existence step") | confirmed verbatim against the log entry's "What it does not contain" section |

## Corrections made during drafting

1. **"E877Z" does not exist** (as a register row token or a log token). description_v2's Open carries "(E877Z, E881,
   E882)" and "(E832, E833; E877Z correction: open above 41)". Resolution: the register row **E877@18882** carries both
   — its finding is the W₀-reach statement whose open column says "whether the reach is bounded for every B is the open
   statement", and its open column carries the correction "E873 to E876's 'V3 stays open for ρ₇ above 34' should read:
   open above 41 by the record's certificates". §12 now cites E877@18882 in both places. (The other E877 row,
   E877@18898, is the V3 census; §12's V3-frontier item cites it separately as E877@18898.)
2. **The brief's token "cap49" is not in the register** (no row, no log token). Carried honestly as "the cap strips'
   native-computation gate" with the three standing citations: E927@19862 (the five checks [L, `native_decide`], the
   kernel route costed 10–13 CPU-days for `stripCheck`), E937@20317 (the 49–51 strip kernel-checked; "the four width
   checks without `native_decide`" not done), E991@23115 (three of four width checks kernel-clean, cap51's compile tail
   queued, "grades … remain [L, `native_decide`] until the gate"). Flagged for the owner in §12.
3. **Unqualified citations to duplicated numbers qualified with @lines** (11 fixes): E987/E988 → "E987, E988@23333" in
   §12 and §13 (E988@23333 is the NStarK-window line per E1000@23476's wording; E988@22910 is the X24/band session);
   the X24 census figures → E988@22910 ("the 142,231-certified/36,779-split root partition was measured BEFORE the
   range-convention fix", verbatim from the log entry, which also carries the emitter bug the kernel caught); the
   E898/E988 emitter bugs → E988@22910 (§6 and §12); E992's general item and per-shape inequalities → E992@23131
   (§6 F16, §12 named item, §12 withdrawals); E989's A_1(S)/13-35/5-vs-542 items → E989@22912 (§12); the F16 pass-set
   study enumerated as E992@23131, E993@23199, E994@23257, E996@23335 (the Claude-session rows).
4. **Date-like tokens reformatted** (2 fixes): §13's "post-register E1023@2026-12-02" / "E1024@2026-12-02" collided
   with the @line convention; now "post-register (2026-12-02) E1023/E1024".
5. **Three verbatim carries left unqualified, per the carry rule** (recorded, not corrected):
   - §0.5 D7: "the separate-window line (E987/E988) is paused (E1000)" — resolves to E987 and E988@23333 (the NStarK
     window line; E1000's own row names them as the paused line).
   - §0.5 D12: "E992's general item … withdrawn" and "E992's per-shape inequalities stand as tested on the 108" —
     resolve to E992@23131, which the same passage cites qualified at its head.
   These are description_v2's own text, carried verbatim; §12 and §13 carry the qualified forms.

## Statements that could not be fully verified against their citation (listed, not silently fixed)

- **E775's grade split (D2).** The clause reads "…an arrangement is near a grid exactly when no two speeds are
  congruent mod 8 (E775 [L]; E774's (B) stays OWED)". The row's grade column is "[L]; [OBS, exact]" without saying
  which half carries which: the first half ("(1,…,7,9) is not within d/8 of any grid") is [L] in the row's finding; the
  near-grid characterization is supported by "45 subsets, exact", which reads as the row's [OBS, exact] part. The
  clause's blanket [L] may therefore over-tag the second half by one notch. Carried verbatim from description_v2 (the
  readers' tags); owner may wish to split the tag at the next description revision.
- **E802's tag abbreviation (D6).** The clause says "two steps PROVISIONAL: covering"; the row's grade is
  "PROVISIONAL: covering **and counting tool** at two steps of item 2". The clause under-reports the counting-tool
  half. Under-statement, not strengthening; carried verbatim.
- **E625's "23,802 certificates banked, checking running"** and **E671's "PROVISIONAL: covering at the hypothesis"**:
  confirmed present in the register rows' truncated display is not possible from the finding column alone; both were
  verified in the log (23,802: 4 log hits; E671's covering-at-hypothesis: in the entry text). No residual doubt.
- **Statements carried from v5 (§1–§9 carried items)** were **not re-audited against their entries** in this pass —
  they are carried compressed with their v5 section origins and v5 (retained unchanged) remains their source of
  record; v5's own compile-diff history (`MECHANISM_MAP_v1…v5_COMPILE_DIFF_v1.md`) covers them. v5 §11's known open
  item — its second compile-diff pass, never run — is carried as owed in §8, and v5 §11's content enters v6 only where
  the folded register cites it.
- **The post-register ledger items** (E1021's GlobalTail recovery and queue; E1023/E1024's wiring) are outside the
  folded register by construction; they were verified directly against the log headers at lines 24391 (E1021),
  24420-area (E1023, E1024) and the log text quoted, and are dated and marked in §13.

## Register-facts-tension discipline (both readings presented, owner arbitrates)

One tension found and presented as both readings (§13.3): E998@23432 flags the tail route's `NStarK` shape as the one
E924@19697 withdrew by name; E999@23456 corrects item 3 (`nStarK_succ_fast` is the owner's native R8 ported, not the
withdrawn shape) and reduces the flag to the window, whose source E1000@23476 already rules must be the cascade's
landing. Both statements stand as recorded; nothing in §0.5 rests on either reading.

## Result

The map is cleared for use as the working map: every §0.5/§12/§13 citation resolves, no statement is stronger than its
source, the grade tags are the register's, and the three residual ambiguities are recorded above rather than silently
resolved. The v6 discipline (§0): every future entry's Consequence line either changes §0.5 or says why not.
