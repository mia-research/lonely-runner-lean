# H1 physical adapter: source-level consumer note — v1

Rules: 1, 6, 13, 15, 18, 20, 22. This note records source interfaces relevant to the new draft `H1PhysicalAdapterV1.lean`. No `BandNoCarve` or `FilterAssembly` module is imported by that draft; no Lean command was run by this reviewer.

## Physical adapter inputs and conclusion

The draft requires an actual arrangement `v`, a subject `k`, `m` satisfying `IsDmin v k m`, a hull tuple `g`, and the explicit finite-set equality

```
Finset.image g Finset.univ
  = Finset.image (fun d : ℝ => d/m) (Fresh.disparitySet v k).
```

This is a concrete normalized-disparity identification, not a hidden claim that every recorded 234-domain point joins an arrangement or that the stored-root join is checked. From `IsArrangement`, `disparitySet_pos` gives positivity of all disparities; `hm.1` places `m` in the set, hence `m>0`. Given a hull clear point `R`, any disparity `d` maps by the displayed equality to some `g i=d/m`, and

```
d * (R/(8*m)) = (d/m) * (R/8) = g i * (R/8).
```

Thus the H1 clearance gives `LonelyAt (disparitySet v k) (R/(8*m))`; `isolatedAt_iff_lonelyAt` converts this to physical `IsolatedAt v k (R/(8*m))`. Since `R≥1` and `m>0`, this is a positive physical time. `cascadeFixes_iff_isolation hv hm` then supplies `CascadeFixes` from the physical `Isolation`. `IsArrangement` carries the native positive-speed/no-stationary and injectivity assumptions explicitly.

The draft concludes with the selected normalized `R`, its `1≤R≤7` bounds, physical isolation at `t=R/(8m)`, `Isolation v k`, and `CascadeFixes` from `1/(8m)`. It does not assert that `R/(8m)` is the cascade's first landing; that is separately supplied by the h1 handover mechanism, not by this adapter proof.

## Existing BandClearPoint and consumer shape

`Fresh.BandNoCarve.BandClearPoint` (`BandNoCarve.lean:37`) is

```
∃ s, 1≤s ∧ s≤15 ∧ (s≤7 ∨ 9≤s) ∧
  ∀ i, 1/8 ≤ distInt (g i * (s/8)).
```

`N8Review.H1Hull.hull_clear_point` gives exactly the clear conjunct with `1≤R≤7`; taking `s=R` satisfies the remaining interface bounds via `R≤7≤15` and the left disjunct. The explicit image equality is the same direction and type used by the existing `clear_of_image`/tuple-routing sources.

The selected native consumer is `Fresh.FilterAssembly.cascadeLandsBelow17_of_clearPoint` (`FilterAssembly.lean:783–879`). Its inputs include an arrangement and `d_min`, `s∈[1,15]`, the branch `s≤7∨9≤s`, and clearance for every physical disparity after normalization by `m`. Its body reconstructs positive normalized disparities, transfers the supplied clear instant to physical time `s/(8m)`, invokes `cascadeFixes_iff_isolation`, and then uses the first-landing/window lemmas to place the normalized cascade landing below 17. This is a source-level interface match for the H1 endpoint; no theorem application or dependency verification is claimed here.

`BandClearPoint` and `cascadeLandsBelow17_of_clearPoint` live in the campaign `BandNoCarve`/`FilterAssembly` source/dependency cone. They are deliberately not imported into the isolated adapter draft. No checked-closure, compiler, axiom, current-234 membership, or assembly result is inferred from the source inspection.

## Status

- **Adapter source draft:** explicit hypotheses and physical time conversion are written in `H1PhysicalAdapterV1.lean`; it has not been compiled here.
- **Existing consumer:** interface and source body inspected only.
- **Stored-domain integration:** not established by this adapter. A caller must supply the exact `himage` tuple identification; no claim that all 234 stored domains do so is made.
- **Proof scope:** per-subject physical isolation and native `CascadeFixes` under those explicit hypotheses; not a new n=8 reduction or universal closure.
