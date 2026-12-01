# fold_report — description_v2 fold (map6), 2026-12-01

Fold of the ten reader tables into `description_v2.md`. Provenance of the
inputs and the numbering-collision warning are in `NOTES.md`; the D1–D7 v1
text is as restated in the brief.

## Census

| quantity | count |
|---|---|
| reader tables folded | 10 of 10 (reader_01.tsv … reader_10.tsv, all present) |
| rows folded | **413** (48, 54, 47, 41, 33, 68, 38, 26, 32, 26) |
| each table's own #COUNT vs actual rows | matches in all 10 |
| #MISSED | `none` in all 10 |
| clauses revised (D1–D7) | 7 (all revised; D3, D6, D7 most heavily) |
| clauses unchanged in content | 0 (D7 stays open but its route shape is revised) |
| new clauses added | 6 (D8–D13) |
| contradictions found between tables | **0** — `grep -ci "contradict"` over all ten TSVs returns 0 in each file; verified directly, not taken from the banked commit message |
| rows carrying withdrawal/correction language | 23 (internal self-corrections, listed in description_v2 "Withdrawals of record"; not cross-reader contradictions) |
| grade tags upgraded by the fold | 0 (no row's grade was changed; nothing became [L] by repetition) |
| grade tags downgraded/withdrawn by entries of record | E784(a) false [P, exact counterexamples, E791]; E750–E753 withdrawn as a route (E754); E992's general item withdrawn over all slow sets (E996); E923@19680 withdrawn in full (E924@19697); withdrawals listed in description_v2 |

## The 59-fact cluster check (brief's list vs the TSVs)

Verified against the tables directly; two attribution corrections:

1. Phase-window arithmetic at quarter-laps — present: E636, E647–E649,
   E652–E656 (the brief's list skips E653, which carries the δ = st step
   result and the 109,273/109,275 count; folded in), E661–E665, E668,
   E670–E671. Confirmed as tagged.
2. Wall as the invariant under pinned relocation + wall-skipping — present:
   E791/E792/E794, supported by E790, E793, E795, E796. Confirmed.
3. Gate islands as exit–entry ratio equalities (E947–E948), six-relay cap
   (E954), chain-shift seams (E958/E959), AP-chain-following with five-zone
   rejoins (E963) — present. **Correction:** the brief's "7/9 threshold"
   does not attach to the AP-chain law in the tables; the two actual
   quantities are E744's $7a/9$ window (base-free displacement, D13) and
   E930's $9/7$ one-move pass ratio (wall-window split, D10). Both folded
   where they live.
4. Crossing chain: reading 2's bridging necessity, first-zone-run law,
   F-threshold — present, E1001–E1010. Confirmed.
5. Escape-phase law $\delta \le |\Delta_i|\cdot|t|$ — present, E926 [L].
   Confirmed.
6. Finite-outcomes iff $R^*$ bounded — present, E938 [P]. Confirmed.
7. Second-pinning decided by slow readings alone + three-window sufficiency +
   one withdrawal — present: E990@22981, E991@23058, E992@23131, E993@23199,
   E994@23257, withdrawal E996@23335. Note these are the Claude-session
   members of the duplicated numbers; their ZCode twins (E991@23115,
   E992@23327, E993@23330, E994@23331) are band-composition entries and are
   folded into D7/Open instead. Confirmed with the @line split made explicit.
8. General-base (P)/(H) and `lonely_of_frozen_window` with no base
   hypothesis — present, E743/E744. Confirmed.
9. Covering-statement form of middle-bound exclusions — present, E841 [T;
   OBS]. Confirmed.
10. G1–G6 displacement regularity — present, E735. Confirmed.
11. StrongGate four-fast-reading requirement — present, E804 [L; covering; P].
    Confirmed.
12. d1 bulk's fixed-instant coverage — present, E636 [L and OBS]. Confirmed.

## TSV anomalies

- Missing files: none. All ten tables present with the 8-column header.
- #MISSED: `none` in all ten (one cosmetic variant: `#MISSED none` vs
  `#MISSED	none` tab forms; content identical).
- Duplicate @line tokens: none anywhere — the numbering collision is fully
  disambiguated by @line, as NOTES.md requires.
- Duplicate entry numbers: 12 numbers appear twice, always with distinct
  @lines — E877, E879, E880, E923, E924, E983, E988, E989, E991, E992, E993,
  E994.
- **Predicted vs observed collision sets differ.** NOTES.md predicted
  E995 and E997 as collisions; in the tables each appears once
  (E995@23329, E997@23399), with E997's follow-ons suffixed
  (E997-AMEND@23453, E997-AMEND-2@23454). Conversely E993 and E994 do
  collide (E993@23199 vs E993@23330; E994@23257 vs E994@23331) and are not
  in NOTES.md's list. Harmless for the fold (disambiguated by @line), but the
  register's predicted list should be corrected.
- Suffixed rows: E923-b@19729, E923-c@19745, E923-d@19761, E923-e@19777
  (reader_07), E997-AMEND, E997-AMEND-2 (reader_10). 6 rows beyond the plain
  E-numbers.
- reader_10 @line ordering interleaves the two sessions (E997-AMEND@23453 and
  E997-AMEND-2@23454 appear before E998@23432): expected from the two-session
  interleave recorded in NOTES.md; rows are entry-ordered, not line-ordered.
- One wholly withdrawn entry sits in-table (E923@19680, withdrawn in full by
  E924@19697); folded as withdrawn, not as content.
- Census note for the owner: the banked commit's message on the tables says
  "381 entries"; the tables hold 413 rows (407 plain-numbered rows of which
  12 numbers are doubled = 395 distinct numbers, plus the 6 suffixed rows =
  401 distinct entry tokens). None of these equal 381; the fold used the row
  census (413). Likely a different counting convention in that message;
  flagged, not reconciled.
- #COUNT footer formatting varies (e.g. reader_06 "68 68" unlabeled,
  reader_04 "headers in range: 41, rows written: 41"); all counts match the
  actual rows.

## What the fold did

- Revised D1–D7 in place, only where a row sharpens or extends; every grade
  tag preserved as tagged (including PROVISIONAL: covering / counting tool,
  PARTIAL scopes, and steer flags).
- Added D8–D13 with the brief's suggested mechanism grouping, adopted as-is;
  three placement decisions documented in description_v2 ("Changes from v1").
- Added "Changes from v1" (per clause, with driving entries) and "Open"
  (D7 plus the accumulated open columns, grouped by object, with withdrawals
  and scope residuals separated).
- MECHANISM_MAP_v6 was NOT written (next step, after the owner reads
  description_v2). No existing file was edited.
