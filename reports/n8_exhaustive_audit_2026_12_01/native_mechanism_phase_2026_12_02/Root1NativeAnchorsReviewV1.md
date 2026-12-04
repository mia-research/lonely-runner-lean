# Root1 native anchors: independent review

Rules: 1, 7, 8, 13, 16, 18, 22.

## Frozen source and check

- Reviewed `Root1NativeAnchorsDec4V5.lean`, SHA-256 `dc900931aabec23f82ee310b4a4f223132856c5e5514cf4386052cbbbb771181`.
- `Root1NativeAnchorsDec4V5.check_v1.json` records exit 0 and the same source hash. All eight printed theorem footprints contain only `propext`, `Classical.choice`, and `Quot.sound`.
- Mathematical and frame review approves `root1_closed_domain_cascade_fixes` for the closed normalized `Root1Domain` stated in `Root1EndpointSlowTransferV4`. This does not prove physical membership in that domain.

## Independent arithmetic and branch review

- The clear-strip map for `Q_i = R*g_i` is `[1,7]`, `[9,15]`, `[9,15]`, `[17,23]`, `[25,31]`, `[33,39]`, `[121,127]` for indices 0 through 6. These correspond to lap labels `[0,1,1,2,3,4,15]`. All interval faces are clear; in particular the fast-reader value 121 is the closed face of lap 15.
- For `X5Band`, the `E/A-direct` route contradicts the X5 inequalities. The remaining E/G and F routes supply exactly `121*g3≤23*g6`, `25*g6≤121*g4`, and `33*g6≤121*g5`; Root1 coordinate bounds supply the other strip faces. Thus `R=121/g6` clears all seven normalized readings, with `1/8≤R/8`.
- For `WBand`, the G route is impossible from `55/9>41/7`; F/A-direct is impossible from `55/9>297/49`. Hence full `ReachesX` forces E and A-direct. Combining their inequalities with the W lower face yields `2695*g5<729*g6`. At `R=33/g5`, the source’s exact bounds put `Q0` in `[1,7]`, `Q1,Q2` in `[9,15]`, `Q3` in `[17,23]`, `Q4` in `[25,31]`, `Q5=33`, and `Q6` in `[121,127]`. This point clears all seven; `1/8≤R/8` follows from `g5≤8<33`.
- In the complement, `¬XClear` and absence of X5/W force the paid Z selector. The Z-entry no-slow facts make the first two `YTailNoU` clauses vacuous; `Root1UClosureDec4V4` then closes that branch. The non-reaching and X-clear branches use the existing paid Root1 theorem.

## Frame and limits

- Each anchor is derived from the actual `ReachesX` branch predicates plus its named X5 or W band; no Y-slow, U, arbitrary time window, or global move budget is assumed.
- The proof converts each native clear point to `CascadeFixes` using the existing `Fresh.Cascade.exists_fixed_of_lonely`. The source marks this `[PROVISIONAL: counting tool]`; that tag must remain attached to the claim.
- The source does not claim that the cascade visits `121/g6` before the X5 clear point, nor does it rely on the optional W-state move from `121/g6` to `33/g5`.
- The checked conclusion is for the normalized Root1 domain only. It supplies no physical arrangement/subject image join, no membership of every physical arrangement in Root1, and no global n=8 theorem. The forthcoming physical consumer must retain `IsArrangement`, `IsDmin`, and explicit normalized-image equality rather than infer membership from this result.
