> **Superseded by `ORDER5_LEAN_PLAN_v2.md` (2026-12-13). Retained unchanged below as the record.**

# Order five in Lean: plan, what is in place, and what is missing (v1)

2026-12-12. Owner, chat 2026-12-12: *"We should now be able to formalise order 5"*, with the external note
`~/Downloads/Order-five A–D — unified displacement theorem and verification boundary.md` (the A–D note). Log E1062.

## 1. Target

**Lean target (owed).** `ExistenceAtN 5` proved natively, in the strong form: for every finite set `ds` of readings with
`1 ≤ d` for all `d ∈ ds` and `ds.card ≤ 4`, there is `R ∈ [1, 4)` with `Lonely 5 ds (R/5)`. With `first_window_landing`
this places the cascade's landing below `R = 4` for every such `ds`; for every subject of an arrangement it also needs the
A1 scaling lemma and the arrangement bridge (owed, §2). The proof must not use `existenceAtN_five`,
`existenceAtN_four`, `five_first_isolation` or `target_forms_agree` (checked by dependency closure, §3).

## 2. The A–D note's proof, piece by piece, against the Lean tree

| piece (A–D note) | content | Lean status |
|---|---|---|
| A1 normalisation | arrangement subject → readings `1 ≤ b ≤ c ≤ d`, `R = 5mt` | owed: a scaling lemma `Lonely 5 (ds/m) ↔ Lonely 5 ds` and the arrangement bridge, both outside the closure of `existenceAtN_five` |
| A2 first event | from a clear `L`, the max-exit map fixes at the first clear instant | **[L]** `OrderFiveWindow.lands_at_place_five`, `window_of_place`; closure clean (§3) |
| A4 width | closed interval of length `≥ 2/d` is not swallowed by `d` | **[L]** `OrderFiveFirstWindow.exists_clear_before` (with a clear instant strictly before the right end) |
| leaf | band witnesses → `Lonely 5 ds (R/5)` | **[L]** `OrderFiveFirstWindow.lonely_of_bands`, `clear_of_band` |
| pair lemma | `(1, b, c)` has a closed clear component of length `≥ 1/c` in `[1, 4]` | owed. `c ≤ 44`: 75 rational polygons (data **not on disk**). `c ≥ 44`: separated-pair, seven-cycle, near-adjacent (sharpened endpoint sweep), medium-gap lemmas (proofs **not on disk**) |
| B3 residual `c ≤ d < 2c` | four-reading clear point `R ∈ [1, 4)` (`R ≤ 399/100` when `c ≤ 44`) | owed. `c ≤ 44`: 236 rational cells (data **not on disk**). `c ≥ 44`: width `2/c` lemmas, balanced-cone theorem (proof **not on disk**) |
| assembly | all subjects | owed |

The A–D note's alternative C route (4,878-state actual-map tree) is larger; the B route is the one planned here.

## 3. Dependency closure `[T exact]`

`experiments/n8/lower/order5_lean/order5_depclosure_v1.lean` walks the full transitive constant closure in the Lean
environment (not `#print axioms`, which reports axioms only). Output `order5_depclosure_v2.out` (`v1.out` is retained; it was cut after the
first match by a formatting step):
`lands_at_place_five` (12,560 constants), `window_of_place` (12,561) and `third_iterate_lt` (12,401) contain none of
`existenceAtN*`, `ExistenceAtN*`, `five_first_isolation`, `target_forms_agree`, `intLRC*`, `Bienia*`;
`five_first_isolation` (23,143) contains `existenceAtN_four`, `existenceAtN_five` and `target_forms_agree`. This settles the
A–D note's D2 question for A2: E1044's claim about `lands_at_place_five` holds, and E1043's about `five_first_isolation`
holds.

## 4. Lean route for the certificates

A cover of a polytope by rational polytopes is not directly a Lean proof. The planned form is a **decision tree** in the
reciprocal coordinates `x = 1/b`, `y = 1/c`, `z = 1/d` (where, by the A–D note's (B1)–(B2) [external], every cell constraint is linear):
- every internal node splits on one rational linear inequality (both sides closed), so coverage holds by construction;
- every leaf either is infeasible (`linarith` from the leaf's constraints) or lies in one cell with laps `(j, k, l)`,
  where `lonely_of_bands` at `R = max(1, (5j+1)x, (5k+1)y, (5l+1)z)` needs the 16 cell inequalities, each by `linarith`.
The A–D note describes its verifier as replaying rational halfspace clipping; if so, each clip is a split and the replay
gives such a tree. Not checked: the verifier is not on disk (§5). The tree is generated
by a script, emitted as Lean, and split across modules (one heavy proof per module). Size is unknown until generated.

## 5. Missing inputs

Not on disk (searched `~/Downloads`, `docs/n8`, `experiments/n8`): the three verifier scripts, `Order-five exact
first-window certificate cells.json`, `Order-five native first-window and actual-cascade theorem.md` (the B proof and
slab bounds) and `Order-five D — Lean dependency bridge and conditional order-eight transfer.md`. With them, the 75 + 236
cells can be replayed and turned into the tree of §4, and the high-speed lemmas transcribed. Without them, both the
certificate and the `c ≥ 44` lemmas have to be rebuilt here.

## 6. Grades

The A–D note's B3 and C are, here, **[external, not rerun]**: nothing in them has been executed or read in proof form in
this repository. The new Lean is [L] (`lake build LonelyRunner.LRC.Spec.OrderFiveFirstWindowN`, 2,580 jobs;
`#print axioms` standard, `experiments/n8/lower/order5_lean/order5_firstwindow_axioms_v1.out`; nested commit `aa199c97`).
