# Exact two-move region inside the saved [25,29) parent — 2 December 2026

Rules: 1, 7, 8, 13, 15, 18, 20, 22. Scope: symbolic derivation for the one previously saved omitted parent; no new arrangement, sweep, data generation, Lean, source edit, or SQL.

## Normalization and parent

`Framework.lean:121–126` defines `InWay d t` using `distInt(d t)<1/8` and a physical-time next opening at `(n+1/8)/d`; `FastestCaptureRetention.opening` uses the same numerator. The saved diagnostic instead uses the scaled coordinate `R=8t`: its `|dR-8z|<1` is exactly the same in-way predicate, and its next opening `(8z+1)/d` is `8` times the physical opening. Thus its `R=1` means physical `t=1/8`, and its values `9/x5`, `33/x6` are scaled `R`; physical instants are `9/(8x5)`, `33/(8x6)`. No extra factor of eight is missing.

Write the saved tuple as `(1,x1,x2,x3,x4,x5,x6)`. Its original closed parent is

`x1∈[2,3], x2∈[2,3], x3∈[3,4], x4∈[5,6], x5∈[7,8], x6∈[25,26], x1≤x2`.

All other sorted inequalities follow from these intervals (the boundary equalities are allowed by the stored closed parent). This is the parent root `(2,2,3,5,7,25)`, not the separate h1 hull.

## Exact region where the saved two moves are forced and clear

The exact subset of that parent on which the saved two-move path is forced and its endpoint is terminally clear is the parent intersected with:

1. `x5 > 7`;
2. `31 x5 < 9 x6 < 33 x5`;
3. `(9 x4 ≤ 7 x5) OR (3 x6 ≤ 11 x4)`;
4. `33 x4 ≤ 7 x6`.

All inequalities are rational/affine; the disjunction is the actual phase-dependent face split for `x4` at the first landing.

Derivation. At scaled `R=1`, `x1..x4` are in `[2,6]`, hence clear; `x6∈[25,26]` is at least distance `1` from the multiple `24` and clear. Only `x5∈[7,8]` can be in the open bad zone around `8`, and it is in that zone exactly when `x5>7`. Thus the first move is forced to `E=9/x5`.

At `E`, `x1,x2,x3` stay in `[1,7]` after multiplication by `E`; `x5 E=9` is clear. `x6 E=9x6/x5` is in the open bad zone `(31,33)` around `32` exactly under condition 2. Its next opening is `F=33/x6`. Meanwhile `x4 E=9x4/x5` lies in `[45/8,54/7]`; it is clear exactly when it is at most `7`. If it exceeds `7`, it lies in `(7,9)` and has competing opening `9/x4`. That opening is no later than `F` exactly when `9/x4≤33/x6`, equivalently `3x6≤11x4`; equality is a genuine tied-setter face and still gives landing `F`. This proves condition 3 is exactly the needed max comparison.

At `F`, `x1,x2,x3` and the pinned reading `1` lie in `[1,7]`; `x6 F=33` is clear. Condition 2 implies `x5 F=33x5/x6>9`; the parent bounds give `x5 F≤264/25<15`, so `x5 F∈(9,15)`. Finally `x4 F=33x4/x6` lies between `165/26>1` and `198/25<9`; it is clear exactly when `x4 F≤7`, condition 4. The native one-reader maximum law (`NativeOneReaderDeformation.physical_deformation_step`, source-level) identifies the inserted reading's opening with the max of this opening and the frozen readers' step. Here the exact phase and comparison checks above identify that max. At F, no reading is in the way, so the next step fixes. This is the same latest-opening handover mechanism as the saved point.

The witness lies in this region: `(x1,…,x6)=(183/80,93/40,253/80,403/80,563/80,2003/80)`. In particular, both cascade comparisons are strict at the witness, and its terminal x4 inequality is strict.

## Tie faces and remaining part of this parent

- `x5=7` is a separate, already clear face at `R=1`; it is not a two-move case.
- `9x6=31x5` or `9x6=33x5` makes `x6` clear at E (closed clearance boundary), so the rank-7 second move is not forced. If additionally `9x4≤7x5`, every reading is clear at E and this is an understood one-move landing. If `x4` is in the way there, the subsequent setter is not classified here.
- `9x4=7x5` is clear at E, so belongs to the first side of condition 3. `3x6=11x4` is a tie between the two openings and is included: either tied setter gives F. `33x4=7x6` is clear at the terminal instant and is included.
- The part of the closed parent not covered by the two-move region or the two explicitly identified clear outcomes (`x5=7`; or `x5>7`, `x6 E` clear, and `x4 E≤7`) remains **not understood** by this derivation. This includes a later `x4`-setter branch when its opening outruns F, an in-way `x4` at E when `x6 E` is clear, and the terminal-failure strip `33x4>7x6`. No claim is made that these points fail isolation; no alternate cascade or certificate is asserted for them.

## Stable inputs

Source hashes were checked before and after the derivation and matched. The stored parent/witness and diagnostic source identity come from the earlier exact audit; this derivation did not rescan its 1,256 face inputs.

| Input | SHA-256 |
|---|---|
| `LonelyRunnerFresh/Fresh/Framework.lean` | `092893c31215d45d238c8231d9c0a5b67dcbc53a9b90e4ab8036a0c36acf5d33` |
| `LonelyRunnerFresh/Fresh/Cascade.lean` | `12651793fb4eb39c57641507fd874c94f32297fb8e5c9ea256a15a9ff8b2eb0f` |
| `LonelyRunnerFresh/Fresh/FastestCaptureRetention.lean` | `65e4c11dfed75927cc674604903e3555d4d979e5dca560cb6726e453ff0e7dc4` |
| `LonelyRunnerFresh/Fresh/NativeOneReaderDeformation.lean` | `d4a2fe528a093eba0976937b5065bbaff94d9b0b4fa17d0c6901ff82a5d83a0c` |
| `reports/n8_exhaustive_audit_2026_12_01/certificate_split_coverage_diagnostic.py` | `ab17326b0d7b3fd8f8d1549de8255c57a857802fc87980691b7fb35ac7c938be` |
| `reports/n8_exhaustive_audit_2026_12_01/certificate_split_coverage_diagnostic.json` | `603f1c717b72b2b106f236556aff1d46b4f4b843d9ed687da4d45c8d5b44cb55` |
| `experiments/n8/bandwin_2529_resisters_v1.json` | `23cc06640db3726e1d96bfffe760596997cb196f986a7ac491eba72a973b9040` |

Grade: exact symbolic mechanism derivation on a specified continuous parent subdomain; not Lean-checked and not an exhaustive classification of the parent complement.
