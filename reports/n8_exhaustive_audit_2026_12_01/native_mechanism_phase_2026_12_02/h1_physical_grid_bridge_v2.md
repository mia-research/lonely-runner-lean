# H1 hull to complete-grid physical path — v2

This version preserves v1 and corrects the theorem namespace and the full moving-coordinate ranges.

Rules: 1, 6, 8, 13, 15, 18, 20, 22. This is a fixed-domain bridge for the already recorded h1 hull/234-domain family, using the complete-grid anchor in `Fresh.gridGlobalIsolation` and the exact conditional handover tree in `h1_handover_mechanism_v2.md`. No new population, sweep, source edit, compiler run, or proof theorem is claimed.

## Target normalization and physical endpoint

Let `g=(g0,…,g6)` be any target in the common closed hull recorded by Batch 6, with

```
g0=1
g1∈[99/32,201/64]   g2∈[237/64,15/4]   g3∈[67/16,17/4]
g4∈[167/32,21/4]      g5∈[7,225/32]       g6∈[2339/64,1175/32].
```

Choose physical subject speed `b>0` and scale `d>0`. Define the endpoint arrangement, with the subject in slot 0 (least speed), by

```
v_target = (b, b+d*g0, b+d*g1, b+d*g2, b+d*g3, b+d*g4, b+d*g5, b+d*g6).
```

All eight speeds are positive and strictly increasing. The exact adjacent order follows from

```
1 < 99/32,       201/64 < 237/64,
15/4 < 67/16,    17/4 < 167/32,
21/4 < 7,        225/32 < 2339/64.
```

The normalized cascade coordinate is `R=8d*t`; its base entry `R=1` is physical time `t=1/(8d)`. The h1 handover conditions are scale invariant, so this realizes every normalized hull target at every positive scale. Setting `d=1` gives the specific `b,b+g_i` form.

## Complete grid anchor

Start at

```
v_grid = (b, b+d, b+3d, b+4d, b+5d, b+6d, b+7d, b+34d).
```

The index vector `(0,1,3,4,5,6,7,34)` is a complete residue system modulo 8: its residues are `(0,1,3,4,5,6,7,2)`. `Fresh.gridGlobalIsolation` applies to `b + idx*d` and gives global isolation at `1/(8d)`, in particular for the subject in slot 0. Thus the starting point is a complete AP/grid arrangement and its subject cascade is fixed at the normalized entry `R=1`. This uses the existing grid theorem, not a new grid-existence argument.

## Ordered one-reader physical path

Keep the subject at speed `b`. Change the seven other speeds one at a time in this order:

1. Move the gap `3` to `g1`.
2. Move `4` to `g2`.
3. Move `5` to `g3`.
4. Move `6` to `g4`.
5. Move the top gap `34` to `g6`.
6. Move `7` to `g5` last.

Each move is the straight scalar interpolation of one physical speed, with all other speeds frozen. Every intermediate speed remains positive. Strict order is preserved at every intermediate point: in steps 1–4 the moving gap stays respectively below the next frozen gap and above the already placed predecessor, by the full moving-coordinate ranges and frozen neighbors:

```
step 1: g1∈[3,201/64], with predecessor g0=1 and next gap g2=4;
step 2: g2∈[237/64,4], with g1≤201/64 and next gap g3=5;
step 3: g3∈[67/16,5], with g2≤15/4 and next gap g4=6;
step 4: g4∈[167/32,6], with g3≤17/4 and next gap g5=7.
```

Each displayed moving interval lies strictly between its stated neighbors. These are whole-segment ranges, including the grid starting endpoint, not just the target-coordinate ranges.

At step 5, `g6` moves from `34` to a value in `[2339/64,1175/32]⊂[33,39]`, always above the fixed `g5=7`. At step 6, `g5` moves in `[7,225/32]`, strictly between the fixed `g4≤21/4` and `g6≥2339/64`. The endpoint is exactly `v_target`.

This is a finite sequence of admissible physical one-reader changes. The existing `NativeOneReaderDeformation.physical_deformation_step` is the exact source-level law for each such change: the new step is the maximum of the frozen-readers' step and the moved reading's labelled opening. No new generic deformation result is required.

## Forced cascade along this path

During steps 1–5, every intermediate subject disparity `g_i` at the base instant lies in a closed clear band: the lower five positive gaps are in `[1,7]` (with `g5=7`), while `g6` is in `[33,39]`. Therefore the cascade remains fixed at `R=1` throughout these lower-four and top-reader changes. The endpoint of these first five changes is a legitimate physical arrangement with the target lower/top gaps and `g5=7`.

During the final change write the varying gap as `s∈[7,g5]`. The other six gaps are already fixed at their target values. Since `s≤225/32<9`, the exact R=1 cases are:

- `s=7`: it is the closed clear face, and the cascade remains fixed at `R=1`.
- `7<s≤225/32`: `s` alone enters the open bad band `(7,9)`; all lower gaps remain in `[1,7]` and the top gap in `[33,39]`. Its opening is `R=9/s`, so the native max/face law forces the first move from `R=1` to `R=9/s`.

For every `s` on this last segment, the full normalized gap vector remains in the same common rectangular hull. The exact subsequent branches are therefore those of `h1_handover_mechanism_v2.md`, with `g5` replaced by `s`: at `9/s`, `g6` blocks iff `9g6>47s` (equality is clear); if it moves, `h1=g6−7g4` selects the positive fixed stop `49/g6` or the negative forced chain through `9/g4`, `9/g3`, E and F/G to `17/g4`. In the negative branch the E setter can vary with `9s` versus `15g3` and `17g2`, but its exact max-law comparison always hands over to `F=9/g1`; all tied faces and the final clear stop are given in the cited h1 v2 report.

Consequently, for every target `g` in the stored common hull, this explicit path starts from a complete grid, preserves positive distinct physical speeds, and reaches the target through the actual forced native cascade mechanism. The initial five deformations preserve the grid entry's R=1 isolation; the last deformation is where the h1 handover branch first changes the subject cascade. This connects the scoped target family to an AP/grid anchor without adding a new mechanism rule.

## Placement and proof-scope limits

The path construction chooses the subject as the least speed and places all seven other speeds above it. It does **not** construct a corresponding path from a complete grid for an arbitrary interior subject with a prescribed signed placement of the same absolute disparities: assigning signed offsets can create repeated/colliding grid residues, so that stronger construction is not established here.

The endpoint cascade claim is placement-independent at the narrower level that the subject's seven positive absolute disparities, after the same normalization and ordering, equal a vector in this h1 hull: the native cascade reads those absolute disparities, so the h1 endpoint law applies to that reading set. That endpoint transfer is not a proof that the original physical arrangement is reached by the displayed least-subject grid path. No claim is made for disparity sets outside the stored hull, for all admissible deformations, or for universal n=8 closure.

## Evidence status and source anchors

**[TREE: existing sources]** `Grid.lean:gridGlobalIsolation` (`:348–359`) gives grid isolation for a complete residue system of indices. `NativeOneReaderDeformation.physical_deformation_step` (`:157 onward`) gives the physical one-reader step law. `NativeReferenceHullNormalization.normalized_weights` is not needed to construct this explicit path; no convex-hull endpoint is inferred from it. The exact cascade tree is taken from the already versioned h1 v2 derivation.

**[P: exact interval/path derivation]** The path ordering and R=1 clearance follow from the displayed rational intervals. Each segment is a single physical-speed change, and all actual gaps are positive and pairwise distinct. This is report-level exact arithmetic, not a new Lean theorem.

**[NOT LEAN-CHECKED HERE]** No compiler or axiom check was run. Source declarations are reused at source level; this report does not claim fresh dependency replay or formal acceptance.

**[SCOPE]** For each recorded normalized h1 target, arbitrary `b>0`, arbitrary scale `d>0`, and subject in slot 0, the construction supplies a concrete complete-grid-to-target path. It does not cover arbitrary signed subject placements by a physical path.
