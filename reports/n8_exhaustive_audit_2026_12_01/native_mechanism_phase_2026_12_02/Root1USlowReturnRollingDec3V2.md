Rules: 1, 7, 8, 9, 13, 15, 16, 17, 18, 20, 22.

# Root1 actual U slow-return — V2 pending root check

[PROVISIONAL: covering] This draft continues only the actual history where Root1 reaches X, the selected X entry reaches Y, x1 and x2 are clear at Y, and x6's lap-8 window is active there (`63g5<17g6`), so the accepted actual rule moves `Y=17/g5` to `U=65/g6`. It studies the exact complementary U face `7g6<65g2`, where x2 is active at U. It does not claim the complementary slow-clear face or terminal clearance.

## Actual move out of U

The accepted `actual_Y_entry_U_x4_clear` theorem applies to this same ReachesX/YEntry/U-active history and gives `65g4≤15g6`. The accepted U-phase arithmetic then clears every reader except x1 and x2. The input face means x2 is active at U and, by `g1≤g2`, x1's status splits the actual selector:

- If `7g6<65g1`, both x1 and x2 are active. Their next openings are `9/g1` and `9/g2`; `g1≤g2` gives `9/g2≤9/g1`. The actual maximum-opening move is therefore U→V1=`9/g1`, including the tie when `g1=g2`.
- If `65g1≤7g6`, x1 is clear at U and x2 is the only blocker. The actual move is U→V2=`9/g2`; equality on x1's clearance face belongs to this branch.

Together with the paid `rn_Y_move_to_U`, the draft composes the actual Y→U→V1/V2 history from explicit Y-clear and entry predicates. It does not use the old Y→V2 theorem, whose premise requires x2 active at Y.

## Clearance at the next slow landing

The x3 reader is clear at either V1 or V2 on this actual U history. Its lower clearance face is `9s≤9g3` from `s≤3≤g3`. For the upper face `9g3≤15s`, split the actual YEntry:

- Direct X5→Y: `15g3<9g5` and U activity `63g5<17g6` give `315g3<51g6`; U slow activity `7g6<65s` gives `51g6<525s`; hence `9g3<15s`.
- W→Y: `55g3<9g6` and `7g6<65s` give `495g3<81g6<825s`; hence `9g3<15s`.
- Z→Y is impossible together with active U: its actual selection guard `15g6<49g5` conflicts with `63g5<17g6`.

Thus the actual downstream x3 reader cannot be the next blocker at V1/V2. The remaining V interactions, including x4 and x5 and a possible x1 rebound at V2, are **NOT UNDERSTOOD** in this result. No fixed-point, whole-Root1, or other-cell conclusion is made.

The Lean draft is `Root1USlowReturnRollingDec3V2.lean`; root owns compilation. Each new theorem includes `#print axioms`. No new vector, population, sweep, cascade, or certifier run was performed.

## Source hashes read

- `Root1Cell0RollingDec3V2.lean`: `cc8820b7bc1537058171e5087746e68afb44d0f8f069331444db569bfc7ffeac`
- `Root1ResidualJoinDec3V3.lean`: `e0a4f561f262053acb1762e32229acfc1830c65fb9c3e5f9ee76a9652ed543a0`
- `ClaudeRoot1NextDec3ReachabilityV2.lean`: `6c9596b7035a6bb59aad2fd9f330447e7d57c4c0b695bda41656ff5a960762c4`
- `ClaudeRoot1NextDec3TailV3.lean`: `7e8b58946ba2972b7ab79060cb97fc6c4d689b0592e951fc80da5ef3969d9d31`
- `ClaudeRoot1NextDec3AssemblyV3.lean`: `ea1892a74de6da1a4d454bc8adb9c0a936c1f201ae8e26dd1fe84f54fcaf0d7f`
- `ClaudeRoot1NextDec3SelectorV1.lean`: `35cdc378b38e26cb203d98053a48cc775ed1fe028195ec9091c7fe2a78954451`
- `ClaudeRoot1Dec3HandoverV1.lean`: `d04712397177f30014471435a02560d3fe54e0880011e292ce59737f23effaad`

V2 source SHA256: `daea4651c87ab33889af21faceabd7e58952c5b90513aaf081e17599f0df576d`.
