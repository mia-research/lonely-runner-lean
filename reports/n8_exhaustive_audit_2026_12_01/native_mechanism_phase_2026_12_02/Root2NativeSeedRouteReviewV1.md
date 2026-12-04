# Root2 native seed route review V1

Rules: 1, 7, 8, 13, 16, 18, 22.

## Source and check

Reviewed the exact source `Root2NativeSeedRouteDec4V2.lean`, SHA-256 `8f62635ade13a1f18a2fc5aba994acdab8079c823bc50214eada11a8fff0e2e4`. Its adjacent check record reports exit code 0, matching source hash, and six declarations, each with only `propext`, `Classical.choice`, and `Quot.sound`. The check records the canonical dependency hashes and states the canonical manifest is unchanged; the external pinned compiler/package trust boundary remains as recorded there.

## Mathematical and FRAME review

The six checked declarations establish only the A-fast branch for the exact closed normalized Parent2 domain. At the named point `A=9/g4` (scaled time), the strict phase `31g4<9g6<33g4` makes `g6` active. The bounds `g6≥25`, `g3≤5` make that phase incompatible with `g3` also active: the upper inequality implies `g4>75/11`, while `g3` activity would require `g4<45/7`. On the fast phase, `A_fast_clear_except_x6` places all other readers in closed clear strips, including the closed `9≤9g5/g4≤15` face. Thus the actual maximum has a unique setter, and the checked move is `A→F4=33/g6`; `F4_clear_all` then proves every reader clear, with boundary clearance retained.

This is a native, speed-defined opening and an actual maximum-opening move followed by a fixed step. The source explicitly does not assert that the cascade from `1/8` visits A. It proves neither the x3-at-A route nor the whole Parent2 domain, any saved-cell coverage, or a physical per-subject application. The broader symbolic route is reviewed separately in `Root2SeedRouteMathReviewV1.md`; this acceptance does not convert that draft into a checked theorem.

The argument introduces no time floor, move budget, density or generic coverage premise. Any later fixed-point conversion through the existing lonely-time result must retain `[PROVISIONAL: counting tool]` at that use. No whole-parent or global n=8 claim is approved here.
