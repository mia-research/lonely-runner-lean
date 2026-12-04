# Root1 native anchor closure (Dec 4, V4)

Rules: 1, 6, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

## Result and status

This is a report-only Lean draft, not yet compiler-checked. Its proposed scope is the closed normalized `Root1Domain` in `Root1EndpointSlowTransferV4.lean`. It does not establish the physical-image/subject join, a global n8 theorem, or any claim about other Root1 families. Exact native clearances at two branch-forced times are composed with the already-paid `exists_fixed_of_lonely` converter; that converter use is marked `[PROVISIONAL: counting tool]` in the Lean source. No trajectory visit to the 121/g6 point is claimed.

Lean source: `Root1NativeAnchorsDec4V4.lean` (SHA-256 `849016ac377918437f1e57eabc47b95b39f19ab8e74a53a1651533a407ff1263`). It includes `#print axioms` for each new theorem. Root owns compilation and acceptance.

## Branch A: X5 band

Under `Root1Domain ∧ ReachesX ∧ X5Band`, the E/direct route is arithmetically impossible. The remaining E/G and F routes imply the closed faces

- `121*g3 ≤ 23*g6`,
- `25*g6 ≤ 121*g4`,
- `33*g6 ≤ 121*g5`.

At the normalized time `R=121/g6` (physical time `R/8`), reader indices `g0…g6` use integer lap labels `[0,1,1,2,3,4,15]`. `ratio_clear` checks the closed interval faces, so equality on a clearance boundary is included. The saved source proves `1/8 ≤ R/8` from `g6≤26<121`. Positivity of all readings is derived from `Root1Domain`.

## Branch B: W band

Under `Root1Domain ∧ ReachesX ∧ WBand`, the G route is impossible, and F/A-direct is impossible. Thus the actual branch faces force E and A-direct. They yield `2695*g5 < 729*g6` and the exact bounds used at `R=33/g5`. The same lap-label vector `[0,1,1,2,3,4,15]` proves all seven native readers clear, with closed faces included. `1/8 ≤ R/8` follows from `g5≤8<33`.

## Assembly

For `Root1Domain`, split on `ReachesX`. The non-reaching branch uses the paid `root1_cascade_fixes`. In the reaching branch, X5 and W bands use the two native anchor proofs. If neither applies, use the paid X-clear conditional theorem when `XClear` holds. Otherwise X-selector trichotomy leaves Z; the paid Z-entry no-slow result makes the two clauses of `YTailNoU` vacuous, and the accepted `root1_cascade_fixes_ext_noU` consumer closes that branch. No additional population scan or cascade run was used.

The anchor implications have exact closed clearance inequalities. The strict branch guards remain those of the accepted `ReachesX`, `X5Band`, and `WBand` definitions. Claims of broader physical or global coverage require a separate join.
