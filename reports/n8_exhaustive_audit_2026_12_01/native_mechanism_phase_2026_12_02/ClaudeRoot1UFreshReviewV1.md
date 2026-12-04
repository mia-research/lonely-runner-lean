# U-to-V2 fresh-x1 landing review

Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

## Checked evidence

The reviewed files match their accepted check records:

- `ClaudeRoot1UFreshDec4PhaseV1.lean`, SHA-256 `fc866302bee8ec6ccbc8b0700da8bd3615cdb078d15f7a38310219e9e7b37b3e`: exit 0, nine theorem footprints, all standard axioms.
- `ClaudeRoot1UFreshDec4LandingV1.lean`, SHA-256 `371eef88e3085c52d072aa92fd71d71d5ea5cb61e13b6b09a93d86f1cd70b68f`: exit 0, fourteen theorem footprints, all standard axioms.

The landing module imports the phase module; both use the recorded checked local dependencies. No source changes are reflected in these hashes.

## Independent mathematical review

The phase context is derived from the actual Root1/ReachesX/YEntry/U entry, the x2 slow-reader conditions, and the strict fresh-x1-at-V2 band. It does not assume V1 windows or a supplied blocker. The exact phase inequalities are consistent with the normalized reading (8g_i t): at V2, (7g_2<9g_1<9g_2) is precisely the open x1 band, and equality faces are clearance.

The derivations used by the landing proof check algebraically:
(49g_5<81g_3), (49g_6<585g_1), (17g_6<105g_3), and (25g_3<17g_5). At V1 the only active candidates are x3 in its strict (15,17) band, x5 in (23,25), and x6 in the strict bands (87,89), (95,97), (103,105). The x6 lap-11 and lap-12 cases force x5 and x3 respectively. The selector compares actual next openings with weak inequalities, so ties are retained; equality faces of all phase bands are assigned to clearance.

The resulting actual opening cases are valid: a V1 x6 lap-13 return moves directly to 105/g6; a V1 x3 return moves to 17/g3; and a V1 x5 return moves to 25/g5, then 17/g3, then 105/g6. At 25/g5, x3 is the only blocker in (15,17); at 17/g3, x6 is the only blocker in (103,105). The remaining readers clear at those points by the stated exact inequalities.

The terminal (105/g_6) theorem correctly requires (9g_6\le105g_1). This is not inferred from the context alone. In each use it follows from the actual forward move: directly from the x6 lap-13 V1 band, from (9g_3\le17g_1) and (17g_6<105g_3), or from (9g_5\le25g_1) and (25g_3<17g_5) followed by the same bound. The complementary late-x1 case is not used as an unconditional 105/g6 move.

## Scope

The accepted theorem proves a cascade fix from the fresh landing 9/g1 under the actual history-derived context, with no supplied landing-window premise. The adapter then proves a fix from V2 if the actual selector moves V2 to 9/g1. It does not prove that V2 selects that move; the V2 selector and other U-entry branches remain separate. This is a local actual-history result, not whole-Root1 or n=8 closure.
