Rules: 1, 6, 7, 8, 9, 13, 15, 16, 18, 20, 22.

# Independent review: Cell0 actual U-tail — 2026-12-03

- **[L] Exact provenance:** `Root1Cell0RollingDec3V2.lean` current SHA256 equals its exit-0 check record. All eight printed rows contain only `propext`, `Classical.choice`, and `Quot.sound`; dependencies include accepted Root1ResidualJoinV3 and ReachabilityV2.
- **[L] Cell scope:** the conclusion is `Root1Cell0 g → CascadeFixes (readings g) (1/8)` for the exact open, strictly ordered Cell0 only. The wrapper derives `YTailOKR` from `Root1Cell0 ∧ ReachesX ∧ YEntry`, then applies the accepted reduced-tail theorem. It does not assume the missing tail premise or claim other cells or excluded outer faces.
- **[DERIVED; L] Slow branches:** Cell0 has `g5>7` and `g1,g2<9/4`; hence `7g5>49` while `17g1,17g2<153/4`. Both slow-reader return antecedents at Y are impossible.
- **[DERIVED; L] U entry:** the first U clearance face follows from `65g2<585/4<175<7g6`. For the second face, split the actual `YEntry` and `ReachesX` disjunctions. A Z→Y entry (`15g6<49g5`) contradicts U activity (`63g5<17g6`). For X5→Y with direct A→X, the exact inequalities give `g4<27g5/35<459g6/2205=(17/81)g6<(3/13)g6`; with A→G→X, `39g4<9g6` directly gives `13g4<3g6`. For W→Y with direct A→X, `55g3<9g6` and `7g4<9g3` give `g4<81g6/385<(3/13)g6`; the G route again supplies `13g4<3g6`. Thus `65g4<15g6`, which is stronger than the weak UClear requirement.
- The actual entry predicates retain strict move faces and the actual `ReachesX` direct/G route disjunction. The proof derives clearance at the resulting U point; it does not replace the cascade with a cell-cover or global-coverage argument. `[PROVISIONAL: covering]` is attached to the named open-cell application as required.
- **Remaining scope:** Items 1/2 remain open beyond this Cell0 subfamily. No statement is made about the other five saved cells, the excluded Cell0 boundary, or whole Root1/global closure.
