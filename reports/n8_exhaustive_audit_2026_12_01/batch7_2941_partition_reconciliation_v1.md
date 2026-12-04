# Batch 7: complete stored29–41 root-to-piece partition audit

Rules: 13, 15, 17, 18, 20, 22. Bounded exact audit of existing4,194 stored roots and8,395 pieces,2026-12-01. No new arrangements/population, certificate generation, existing mathematical-checker evaluation, Lean invocation, active proof edit or integration implementation. Root owns compilation. Existing covering claims are **[PROVISIONAL: covering]**, supporting clearance on these fixed stored domains.

## Outcome and boundary

[T234/234 plane domains; T3960/3960 window-root partitions; TREE] All4,194 stored D64 input leaves are accounted for. The8,395 stored window pieces cover **every point of the entire closed parent box** for each of3,960 window-certified roots, including all faces, edges and vertices. No uncovered microcell and no overlapping piece interior was found. The other234 roots are exactly the disjoint Batch6 plane-domain ledger, whose two existing side-window types cover their continuous domains. No failed record was silently counted as a window-piece root.

All8,395 JSONL piece payloads match their actual generated source declarations, face expressions, domains and payload arguments. The source bookkeeping includes all33 chunks and contiguous global piece IDs0…8394. Primary input hashes match the census and remain unchanged across the audit read. A separate complete-expression check confirms the same33 source hashes before checking the entire face bodies and theorem statements.

This is a complete finite **data/domain check for this stated stored root set**. The4,194 inputs are the earlier certifier's residual D64 leaves, not every normalized tuple in29–41. The audit does not prove the original root/census reduction exhaustive, obtain bank membership for every arrangement, instantiate the234 plane records in Lean, or discharge the current universal h2941 input. Existing source soundness and required compiler/axiom replay remain separate.

## Exact population accounting

| Stored input range | Input roots | Window roots | Stored window pieces | Batch6 plane roots | Window closed-union failures |
|---|---:|---:|---:|---:|---:|
|29–31|966|966|2,051|0|0|
|31–33|1,377|1,377|3,001|0|0|
|33–35|1,134|1,134|2,405|0|0|
|35–37|377|143|261|234|0|
|39–41|340|340|677|0|0|
|Total|4,194|3,960|8,395|234|0|

For each range the actual JSONL leaf IDs are disjoint from manifest failed IDs, and their union equals every index of the original stored input list. Each parent (D,n) is read from that list. Every generated piece's range/leaf/child provenance is joined to its JSONL record; no join is inferred from matching population totals. The234 non-window parents match Batch6's exact(D,n) keys and no other missing root is accepted.

The37–39 source family is not part of these five residual input files; its separately audited records and the original easy-root certificates are not silently included in this table.

## Entire closed-box coverage, including the boundaries

[T; PROVISIONAL: covering] Every stored parent is D64, with six free reading faces `[n_i/64,(n_i+1)/64]` and a pinned reading exactly1. All stored pieces use D64/128/256/512 and integer k,w faces. After multiplication by512 and subtraction of the parent lower corner, each free parent coordinate is[0,8], and every piece face is an exact integer in that interval. The audit verifies containment, strictly positive free-coordinate widths and the unchanged pin for every piece.

The exact union check uses a bit for each of the8^6 **open microcell interiors** of that relative parent grid. A piece with integer lower/upper faces marks the Cartesian product of coordinate cell-index intervals

`L_i ≤ index_i < U_i`.

A bit represents a whole open six-dimensional cell, **not a representative arrangement or one evaluated point**. The tensor-product bit mask is built by integer shifts. For every one of the3,960 window roots, the union mask equals the full parent mask. Interior overlaps are also checked exactly and are zero.

The boundary argument is explicit:

1. Every marked open microcell lies wholly inside at least one stored piece because all faces are integer-aligned on this grid.
2. The stored piece uses closed face inequalities, so the **closed closure of that whole microcell** also lies in that same piece. This is a direct coordinate-containment statement.
3. Every point of the closed parent box, including outer vertices and interior subdivision faces, belongs to at least one closed microcell. At a maximal coordinate8 choose the adjacent cell7; at the minimum0 choose cell0; interior grid boundaries are included in their adjacent closures.
4. Full coverage of all open microcell interiors therefore implies full coverage of the closed parent. No boundary is discarded as measure-zero.

This does not rely on the old seven-coordinate volume gate, whose pinned factor made its measure identically zero, nor on positive six-dimensional volume totals alone. It is an exact aligned rectangle-union calculation with an explicit closed-boundary derivation. No new physical speed vector or cascade trace was generated.

## Sorted-infeasible dropped children are unnecessary for these inputs

[P/T4194/4194] Every point in every one of the4,194 original parent boxes is already sorted. The first free lower face is at least1; for every adjacent free-coordinate pair, the audit verifies

`n_i + 1 ≤ n_(i+1)`.

Consequently the earlier coordinate's entire closed upper face lies below the next coordinate's entire closed lower face. In these files the separation is stronger than equality. All per-parent integer separation margins are recorded.

A nonempty subbox contained in such a parent cannot contain only unsorted points. Thus no sorted-infeasible dropped region is needed to complete a parent in this fixed population. The union audit independently covers the full parent, making it unnecessary to reconstruct discarded search-tree nodes from a generator that did not persist them. This is not a claim that sorted pruning is vacuous in all other certificate families.

## Source and JSONL identity

[TREE] The primary audit reads all33 actual `BandWin2941_r_c.lean` sources and verifies, for every piece:

- Its range/leaf/child source provenance matches one unique JSONL record.
- Every entry in wK2941, wW2941 and wJ2941 equals the recorded k,w,j vector.
- Both face denominators equal the recorded D.
- The actual call to bandWindow_of_int uses that D, those K/W/J names, and the exact four recorded rational-window numerator/denominator arguments.
- Every JSONL piece has one source match; no extra source piece or repeated global ID is accepted.

These checks preserve the actual bridge to the existing piece soundness theorem; they do not evaluate its `decide` hypotheses anew.

## Supplemental complete-expression check

Root identified that denominators alone would not establish full face-expression identity. The separate `batch7_2941_face_expression_check_v1.py/.json` therefore checks **all8,395 complete lower and upper expressions** against

```
fun i => ((wK2941_pid i : ℝ) / D)
fun i => (((wK2941_pid i + wW2941_pid i : ℤ) : ℝ) / D)
```

It also compares the **complete per-piece theorem statement**, including its hbox domain using those exact wF0/wF1 names and its BandWindowType conclusion. Only whitespace is removed; identifiers, casts, arithmetic operators, denominators and the entire statement content are preserved. All8,395 pass. All33 source hashes match the primary inputs, and the supplement links the primary evidence file's hash. The expensive union calculation was not repeated after unchanged inputs.

This source-expression check closes a precision limit of the initial parser rather than claiming a new source or certificate failure.

## Current consumers and what this does not instantiate

[TREE; PROVISIONAL: covering] Existing `BandWindow1723Data.bandWindow_of_int` proves each real box's WindowCert from its exact integer conditions. Current per-piece source proofs invoke it; chunk, Grand and BandWin2941Tranche theorems then compose membership implications. Batch5 already verified that Band2941Cover's expression equals the Grand's hypothesis after whitespace removal, and recorded historical successful chunk builds, earlier failed gates and later repair claims separately from root's fresh replay.

The present check establishes the additional **closed geometric root→piece link** for the3,960 successful stored roots. It does not assert that a source `decide` gate has freshly passed or replace the required root-owned clean replay and axiom inspection.

The234 caps roots have no pieces in this window JSONL and are not falsely declared covered by Band2941Cover. Batch6 supplies exact domain arithmetic for the **already recorded** h1-positive and h1-negative variable windows, matching the existing SideWindowCertV API and all234 closed domains. That evidence is distinct from constructing current Lean records and adding their alternative to a consumer. The original generic h2941 consumer can accept a schema6 disjunct, but no integration implementation was made here.

All4,194 stored leaves consequently have a bounded data-level clearance account using existing certificate content. The universal arrangement→stored-root membership step, the original easy/root census evidence and other band/tail branches remain their separately scoped audit questions. No universal BandCertData6 conclusion is claimed.

## Durable evidence and status

- `batch7_2941_partition_reconciliation_v1.json`: complete4,194-parent dispositions,8,395 piece-domain records, exact union results, all source joins, per-range counts, input hashes and Batch6 evidence hash.
- `batch7_2941_piece_source_ledger_v1.json`: complete8,395 source/payload identity ledger.
- `batch7_2941_partition_reconciliation_v1.py`: reproducible read-only fixed-domain accounting and exact bit-union check.
- `batch7_2941_face_expression_check_v1.py/.json`: complete-expression/statement supplement over unchanged source inputs.

Primary audit observation09:58:58UTC; supplemental source check10:00:35UTC,2026-12-01. No baseline or read-run drift was found. There are no uncovered window-parent exceptions or source/data mismatches to park; the234 alternative-type cases retain the explicit Batch6 status and limits. No new population, generator run, proof implementation or assembly closure follows from this completed bounded check.
