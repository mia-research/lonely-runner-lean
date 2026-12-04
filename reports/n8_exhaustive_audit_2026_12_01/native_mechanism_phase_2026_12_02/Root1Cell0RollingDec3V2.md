Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

# Root1 Cell 0 reduced-tail applicability — V1

[PROVISIONAL: covering] This is a report-only derivation for the exact existing open saved cell ordinal 0 of parent id 1. It proposes an actual `CascadeFixes` result on that cell by applying accepted Root1 mechanisms after discharging their reduced Y-tail premise from Cell0 and the actual prefix. The Lean draft is `Root1Cell0RollingDec3V2.lean`; root owns compilation. V1 remains preserved and uncredited after compile failure; V2 fixes the diagnosed positivity, conjunction projection, Z-branch normalization and Cell0 lower-bound binding issues. No faces outside the saved open cell are included.

## Exact domain and proposed result

`Root1Cell0` is the exact open region: `2<g1<9/4`, `2<g2<9/4`, `4<g3<5`, `41/8<g4<6`, `7<g5<8`, `25<g6<26`, together with the source cell's strict ordering `1<g1<g2<g3<g4<g5<g6`. The cell definition and saved-record identity were accepted in `Root1ResidualJoinDec3V3`.

The draft proves `ReachesX ∧ YEntry → YTailOKR` on this cell and then applies accepted `rn_root1_cascade_fixes_ext_R`. If accepted by root's compiler, this yields actual `CascadeFixes` for every point in the exact open Cell0, including both actual prefix alternatives to X. It says nothing about other cells or excluded tick faces.

## Derivation of the outstanding U face

The reduced Y-tail has two slow-reader branches and one U branch. On Cell0, `g5>7` while `g1,g2<9/4`, so `7g5>49` but `17g1,17g2<153/4<49`. Thus neither `7g5<17g1` nor `7g5<17g2` can occur; both slow-reader Y-tail conditions are vacuous.

If U is active, `63g5<17g6`, its first clearance face follows directly: `65g2 < 65·(9/4)=585/4 <175 <7g6`, using `g6>25`. It remains to show `65g4≤15g6` from the actual prefix and Y-entry branch.

- X5→Y and A→X: `15g3<9g5` and `7g4<9g3` give `35g4<27g5`. Together with `63g5<17g6`, these imply `g4<(459/2205)g6=(17/81)g6 <(3/13)g6`; hence `65g4<15g6`.
- X5→Y and G→X: the actual G route includes `39g4<9g6`, directly giving `13g4<3g6`, hence `65g4<15g6`.
- Z→Y: actual selection requires `15g6<49g5`. With U activity, `63g5<17g6`; multiplying these strict inequalities by 63 and 49 gives `945g6<3087g5<833g6`, impossible. Thus this actual entry cannot coincide with active U.
- W→Y and A→X: W's actual X band gives `55g3<9g6`; the A route gives `7g4<9g3`. Therefore `385g4<81g6`, and `81/385<3/13` because `1053<1155`, so `65g4<15g6`.
- W→Y and G→X: again the actual G route's `39g4<9g6` directly gives the U face.

These are exact strict/open branch inequalities; the conclusions are weak clearance comparisons, so equality at the U clearance face is included. The theorem uses the accepted `YEntry` predicate, whose disjunction carries the actual setter comparisons and ties; no free choice of a blocked reader is substituted.

## Scope and status

This result discharges the reduced Y-tail premise on Cell0 using actual `ReachesX` and `YEntry`; it is not a conditional wrapper requiring `YTailOKR` as input. The Lean theorem is still only a proposed result pending root's serial compile and axiom review. `[PROVISIONAL: covering]` labels the saved-cell/domain application claim. No population, vector, cascade or certifier run was made.

Inputs read from the accepted source modules (SHA256):

- `Root1ResidualJoinDec3V3.lean`: `e0a4f561f262053acb1762e32229acfc1830c65fb9c3e5f9ee76a9652ed543a0`
- `ClaudeRoot1NextDec3ReachabilityV2.lean`: `6c9596b7035a6bb59aad2fd9f330447e7d57c4c0b695bda41656ff5a960762c4`
- `ClaudeRoot1NextDec3AssemblyV3.lean`: `ea1892a74de6da1a4d454bc8adb9c0a936c1f201ae8e26dd1fe84f54fcaf0d7f`
- `ClaudeRoot1NextDec3SelectorV1.lean`: `35cdc378b38e26cb203d98053a48cc775ed1fe028195ec9091c7fe2a78954451`
- `ClaudeRoot1Dec3HandoverV1.lean`: `d04712397177f30014471435a02560d3fe54e0880011e292ce59737f23effaad`

V2 Lean source SHA256: `cc8820b7bc1537058171e5087746e68afb44d0f8f069331444db569bfc7ffeac`.
