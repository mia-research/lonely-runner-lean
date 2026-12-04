# 25–29 residual-domain match: slow-reader clearance extension, v1

Rules: 1, 7, 8, 13, 15, 18, 22.

## Finding

**[PROVISIONAL: covering]** The already checked parent-0 cascade has a direct continuous extension over the recorded parent with ID 48, tuple `(2,3,3,5,7,25)`, once its first three readers are handled by a common time-window clearance lemma rather than the old, narrower coordinate bounds. The two strictly sorted residual cells recorded for parent 48 lie wholly in that extension domain. This is a specific additional domain match, not a population closure claim. The extension argument below is exact but has not been Lean-checked; parent 48 is not marked paid until the root formalizes/checks this bridge.

## Reused fast-core tree and the only changed obligation

Use the same normalized readings `(1,g1,…,g6)` and scaled time `R=8t` as `Parent2529CascadeV3`. Keep the original fast-coordinate bounds

`5 ≤ g4 ≤ 6`, `7 ≤ g5 ≤ 8`, `25 ≤ g6 ≤ 26`.

Replace the original slow-coordinate bounds by `1 ≤ g1,g2,g3 ≤ 4`, retaining sorted order. Parent 48 satisfies this: its intervals are `g1∈[2,3]`, `g2∈[3,4]`, `g3∈[3,4]`.

The narrow old `g1,g2` bounds are used to clear those readers at the listed states. The old `g3≤4` upper bound also enters the reachability elimination for the x3 blocker at A/H; the proposed extension retains this upper bound. For all three slow readers, the replacement clearance fact is stronger and uniform: for any `d∈[1,4]`, every state with `1≤R≤7/4` is clear, because

`1/8 ≤ dR/8 ≤ 7/8`,

which is the closed clear window for integer lap zero. The same includes the initial `R=1` state. At equality on either face the framework clearance statement is non-strict, so these endpoints remain clear.

All possible reference-tree endpoints lie in that interval, with the incoming-branch conditions used where needed:

| State | Exact scaled-time bound |
|---|---|
| Initial | `R=1` |
| E=`9/g5` | `9/8 ≤ R ≤ 9/7` |
| F=`33/g6` | `33/26 ≤ R ≤ 33/25` |
| A after E blocker | `7g5<9g4`, `g5≥7`, hence `R=9/g4<81/49<7/4` |
| A/H after F blocker | `7g6<33g4`, `g6≥25`, hence `R=9/g4<297/175<7/4` |
| G=`41/g6` | `41/26 ≤ R ≤ 41/25<7/4` |

The reference vector `(1,2,2,3,g4,g5,g6)` satisfies the already checked parent theorem and has the same fast coordinates. Its existing E/F/A/H/G case tree therefore supplies an actual fixed endpoint `R` in the stated interval. At that endpoint, the fast readers are identical and clear; the replacement window lemma clears all three new slow readers. The existing `exists_fixed_of_lonely` bridge then gives `CascadeFixes` for the new full readings from `R=1`'s start. This is a bounded-clear-point transfer, tagged [PROVISIONAL: counting tool] at that bridge. It does **not** prove that the new readings follow the same intermediate setter word or first landing as the reference vector.

## Exact residual match

The fixed status table contains two roots whose fast tuple is exactly `(5,7,25)` and whose first three integer coordinates are at most 3:

| Parent ID | Root tuple | Strictly sorted residual cells | Status |
|---:|---|---:|---|
| 0 | `(2,2,3,5,7,25)` | 4 | Already discharged over its full parent by `Parent2529CascadeCompositionV1` |
| 48 | `(2,3,3,5,7,25)` | 2 | New candidate for the slow-core extension above |

For parent 48, the two exact cell records are `[48,0,0,2,0,0,0,8,4,16,16,16,16]` and `[48,0,4,2,0,0,0,8,16,16,16,16,16]`. Under the stored schema `[parent_id,lo1,…,lo6,hi1,…,hi6]`, offsets are sixteenths from the root tuple. Both cells have all three slow coordinates within `[1,4]`; their last three intervals are exactly the parent fast intervals `[5,6]`, `[7,8]`, `[25,26]`. The residual artifact already restricts these open cells to strictly sorted points. Hence the whole parent-48 sorted domain, not merely the two cells, is inside the proposed extension box, and both omitted regions match the same actual cascade tree.

The scan was restricted to the existing status and residual files. It found two tuples satisfying the stated integer-box test (IDs 0 and 48), six strictly sorted residual cells in total, and no residual cell in either tuple outside the extension box. This finite match is not evidence about roots with other fast-coordinate tuples.

## Exact algebra to formalize

The new clearance helper should assume `1≤d≤4` and `1≤R≤7/4`; multiply by positive 8 to obtain `1≤dR≤7`, then divide by 8 to put `d(R/8)` in `[1/8,7/8]`, and apply the existing closed-window clearance lemma with lap `0`. For the path bound after F, `7g6<33g4` and `g6≥25` yield `175<33g4`; positivity gives `9/g4<297/175`, and `297/175<7/4` is the integer inequality `1188<1225`. After E, `49<9g4` gives `9/g4<81/49`, and `81/49<7/4` is `324<343`. Other endpoint bounds follow directly from the fast-coordinate intervals. These strict branch inequalities are used only to bound the incoming A/H state; the tree's phase boundaries themselves retain the existing closed-clear/open-block convention.

The root-owned formal bridge uses the existing reference-parent bounded-terminal theorem, then replaces slow readings at that endpoint. Existing parent-0 theorem is not itself an implication for parent 48: its `Parent` predicate still has the narrower slow bounds. The first-word transport question remains separate.

## Limits and still-unmatched remainder

This match explains the feature (all slow readers lie in the clear-time window while the same fast core drives the tree), supplies the forcing route (the unchanged fast-reader handovers), and identifies it as the same displacement mechanism as parent 0, conditional on checking the extension. It does not classify other residual roots. Roots with different fast integer coordinates, or with a slow coordinate outside `[1,4]`, remain **NOT UNDERSTOOD** unless a separate exact domain-to-mechanism match is supplied. No isolation failure is inferred.

## Input provenance

Read-only inputs and SHA-256 at inspection:

| Input | SHA-256 |
|---|---|
| `band2529_population_parent_status_v4.jsonl.gz` | `b8859f68d5e9c839b3469935e893ba9b6f8135ec81b326b0b69daee95d47ce88` |
| `band2529_population_sorted_residual_cells_v4.jsonl.gz` | `6a50f9fa1251629cfd8d60fb9e5fa543a15925ff56bdd470aa7e7de2a356def5` |
| `Parent2529CascadeCompositionV1.lean` | `10617b94c762fa5cd34de34395eab0c69768dad545719d6ddd20376acbf181f9` |
| `Parent2529CascadeV3.lean` | `2ba26e14423290afb7d22a1e5cc5f18e903e8ad4a3e40adb6e8d5ace51e2bd03` |

This note makes no claim that source-level split ancestry can be recovered from merged leaves, and it does not rerun a population, generate a vector, execute the cascade, invoke Lean, or alter source/data artifacts.
