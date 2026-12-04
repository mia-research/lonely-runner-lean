# Historical cap-49 gate reconciliation v1

Rules: 13, 15, 17, 18, 20, 22.

## Disposition

**Source-level proof chain: inspected and mathematically substantive. Historical declaration/output acceptance: unverified in the surviving evidence.** Do not describe `checkRoots 49 42 = true` or its consequence as a checked/replayed theorem until the native evaluator declaration has an actual Lean acceptance record in its historical project context, or an isolated replay is completed by the audit owner.

This is a replay/provenance gate, not evidence that the bounded real-domain argument is mathematically missing. No compiler, generator, certificate/data writer, active proof source, or audit database was used or changed in this check.

## Exact historical gate and consumers

The source blob `5b6f4a6ada81a0a8af83e198a1ca375b47625ebd`, path `LonelyRunnerFresh/Fresh/BandBoxChecked.lean`, contains:

```lean
theorem bandRootsChecked : checkRoots 49 42 = true := by
  rw [← checkRootsParallel_eq]
  native_decide
```

`BandBoxChecked` imports `ChainBoxChecked`, `BandNoCarve`, and `TailStrip49Checked`. `ChainBoxChecked` imports `ChainBoxCompute`; `ChainBoxCompute` defines `checkRoots cap depth` as a boolean traversal over `a = 1..cap` and, for each `a`, every nondecreasing six-tuple `a ≤ b ≤ c ≤ d ≤ e ≤ f ≤ cap`. Each center tuple becomes a `root` of six half-unit faces. `cover` accepts a box when `accept` finds a common cell in one of the two first windows satisfying the window and all face checks; otherwise it bisects its widest face and recursively checks both halves, to depth 42.

The source-level soundness chain is explicit in `ChainBoxChecked`:

- `accept_sound`: an accepted box gives `BandNoCarve.BandClearPoint` using the `TailStrip49.window_sound` and `face_sound` facts.
- `cover_sound`: induction on depth lifts accepted leaves over both halves of each recursive split.
- `root_sound`: turns center face bounds into `InFaces`.
- `clearPoint_of_checked_cap`: for any `g : Fin 7 → ℝ` with `g 0 = 1`, monotone order, and every coordinate in `[1,cap]`, maps the six non-pinned coordinates to centers `kᵢ := min cap floor(gᵢ+1/2)`, uses `checkRoots cap depth` to select their sorted root, and invokes `cover_sound`. Its conclusion is a real-valued `BandClearPoint`, not just a finite integer tuple result.

The cap-49 caller is also explicit. `outsideBelow17_of_checked_cap49` constructs the normalized tuple via `BandNoCarve.bandTuple`, sorts it, obtains its pin `1`, applies `clearPoint_of_checked_cap` with `bandRootsChecked`, transports clearance back through the tuple image, and calls `cascadeLandsBelow17_of_clearPoint`. The exact proposition is `OutsideBelow17` (source definition in the imported filter assembly: normalized maximum greater than 17 but all readings at most 49 implies the cascade lands below 17).

The recovered `GlobalTailAssembly.normalized_band_through51` uses `clearPoint_of_checked_cap ... bandRootsChecked` in the branch `g 6 ≤ 49`; for `g 6 > 49` and `≤51`, it calls the distinct `TailStrip49.tailStrip49_clearPoint`. `survivingGlobalTail_of_failure` then derives `51 < g 6` from failure of arbitrary-time clearance. Therefore an accepted cap-49 gate would pay the exact bounded band step in that recovered assembly, subject to its other explicit premises. This does not establish the later line/plane/capped residual clearance inputs or global n=8 closure.

## Acceptance evidence audit

The current workspace's saved Git source census records the exact checker, soundness, and caller blobs in historical trees `a5a3f3e4ad76d79a747c6e4132e05eb93fc90414` and `f2c6adeaaf708901e43565a04f51a89367e8b9e2`. Commit `1be1611b71bd49c03f52ae66d201e9e6aed44ca4` (2026-11-13, subject “Verify the bounded n=8 cascade and assemble the tail obligations”) contains `BandBoxChecked.lean`, `ChainBoxChecked.lean`, and `ChainBoxCompute.lean`. This establishes historical source provenance and source content.

In the inspected historical commit tree, the only file matching build-log names is `LonelyRunnerFresh/ports/build.out`, which is zero bytes. The tree has no `.olean` for these modules and no recorded `checkRoots 49 42` output, `#print axioms bandRootsChecked`, or successful module build transcript. The same check of current local filenames found no `BandBoxChecked.lean`, `ChainBoxChecked.lean`, or `ChainBoxCompute.lean` source/olean artifact outside the saved historical candidates. Existing `target_routes_reconciliation_v1.md` says directly that these `native_decide` uses are raw historical source and “must not be described as a completed current kernel replay; the latter was not attempted here.”

The commit subject and the presence of complete theorem bodies are not acceptance output. Conversely, the absence of an acceptance transcript is not proof that Lean rejected the theorem. Hence the gate status is **unverified**, not pass and not fail. `native_decide` would matter only if the exact declaration successfully elaborated in the intended environment; its spelling alone establishes neither result.

Separate evidence must stay separate:

- **Source bodies:** inspected; the checker-to-real-domain soundness and cap caller are in source.
- **Recorded actual acceptance/axioms:** no matching record found for `bandRootsChecked` / `outsideBelow17_of_checked_cap49` in the scoped historical/current artifacts.
- **Clean replay:** none performed here. The general audit's clean replay status for other sources cannot be transferred to these historical modules.
- **Related later result:** E937 records a compiled, kernel-clean `TailStrip49Kernel` for the adjacent `[49,51]` strip after replacing its prior `native_decide` checks. That is a different proof and does not accept or discharge `checkRoots 49 42`.

## Practical implication

Before assigning new bounded-band mathematics to this branch, resolve this finite gate in the source-owning audit/replay workflow. If the historic proof is accepted or the same exact check is replayed successfully, credit the cap-49 real-domain reduction as available; the remaining claims stay at their actual conditional consumers. Until then, retain this as an unverified historical gate and do not say the bounded mathematics has been proved/replayed end to end.
