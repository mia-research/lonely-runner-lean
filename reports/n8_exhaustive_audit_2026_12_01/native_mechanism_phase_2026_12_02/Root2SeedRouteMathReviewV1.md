# Root2 seed-route math review V1

Rules: 1, 7, 8, 13, 15, 16, 18, 22.

Reviewed `Root2SeedNativeRouteDec4RootDraftV2.txt`, SHA-256 `ae6e7e95879520fbf634a16e0dc376a2e7daff047463b5864ffa347b38664f70`, as a symbolic mathematical draft. This review is not Lean acceptance or paid theorem credit.

## Finding

The exact interval derivation and branch split are algebraically consistent for the entire stated closed normalized Parent2 box. At `A=9/g4`, only `g3` or `g6` can be active. The active bands are strict; their non-coexistence follows from `g6≥25` and `9g6<33g4`, which imply `g4>75/11` and then `9g3/g4<33/5<7`. If `g6` is active, `A→F4=33/g6` clears all readers. If `g3` is active, `7g4<9g3` gives `g3>14/3` and `g4<45/7`; at `X=9/g3`, the stated bounds leave only `g5` and `g6` as possible active setters. The `X→T/Y`, `Y→T`, and `T→F7` branches preserve the strict active intervals and closed clear faces; the listed endpoint bounds put every reader in a closed clear strip.

The selector split is over readers active at the current instant, and the maximum comparison is weak, so ties remain included. In particular, `Y` may be selected while `g5` is clear at `X`: a clear reader does not compete in the maximum, and `g5` may enter its strict `(15,17)` active band by `Y`. Do not compare `Y` with `T` as though `g5` were active at `X` in that branch.

The fixed-point conversion is frame-compatible as a reuse of the existing `exists_fixed_of_lonely` result: the points are speed-defined native opening instants, and an all-clear point at or after the normalized start supplies its stated premise. Keep `[PROVISIONAL: counting tool]` on this converter. This route does not assert that the actual cascade visits `A`, impose a clock or move budget, or establish membership for another parent or physical arrangement.

## Scope and status

This review approves the mathematics and proof shape of the draft only. The six-declaration `Root2NativeSeedRouteDec4V1.lean` has SHA-256 `39f429b3800dea4cdeae573d51523468bc4c5973d2aa61527b8608b81d46c374` and remains pending root's serial check. The parent-wide conclusion receives no Lean or integration credit until the exact source/check record is accepted. No residual-cell or other-parent coverage is claimed.
