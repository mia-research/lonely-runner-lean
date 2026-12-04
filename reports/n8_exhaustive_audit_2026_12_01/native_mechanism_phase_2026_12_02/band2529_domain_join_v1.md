# Band [25,29) live domain-to-mechanism join — 2 December 2026

Rules: 1, 7, 8, 13, 15, 18, 20, 22. Scope: read-only comparison of current live tranche sources with the prior exact witness audit; no Lean run, search, or source/data edit.

- **Repair that landed:** the resister Grand is now structurally factored into 1,103 existing chunks, 11 sub-Grands, and `BandWin2529RGrand2`. `subcovAll` is only the disjunction of those chunks' existing closed-face predicates (`BandWin2529RGrand2.lean:62–112`). The new `Band2529Tranche` joins the main Grand, resister Grand, and `BulkRowCover` at the old h2529 consumer shape (`Band2529Tranche.lean:67–82, 90–129`). This fixes the former oversized-monolith / consumer-interface handoff at source level; it does **not** alter or partition the resister geometry.
- **The domain premise remains external:** `h2529_discharged` still requires `hcovering : ∀ gs, BandRange gs → BandSorted gs → 25 ≤ gs 6 ∧ gs 6 < 29 → Band2529Cover gs` (`Band2529Tranche.lean:117–129`). `Band2529Cover` is exactly `BulkRowCover ∨ (Band2529MainCov ∨ RGrand2.subcovAll)` (`:67–70`). No theorem in this tranche derives that universal premise from band bounds. This is the precise remaining consumer premise.
- **Stored parent and witness remain unaccounted for by the emitted geometry:** old parent root `(2,2,3,5,7,25)` contains the strictly interior exact point `g=(1,183/80,93/40,253/80,403/80,563/80,2003/80)`. The previously recorded closed-face check says it belongs to neither the complete current main-piece union nor the complete resister-piece union; both resister pieces intersecting this root fail the third free coordinate, with upper face `25/8 < 253/80`. The current RGrand2 source expressly imports the same 11 sub-Grands generated from `bandwin_2529_split_leaves_v1.json`; the sub-Grand emitter header states these replace the monolith using that same data source. Factoring a disjunction cannot make this point satisfy one of its leaves. The prior exact audit also excludes `BulkRowCover` at this point, so this witness does not satisfy `Band2529Cover`.
- **No domain-to-mechanism repair is present for this point:** `BandWindowType g` is constructible from the exact existing `WindowCert` shape using the already-known cascade landing `2640/2003`; that is pointwise certificate existence, not membership in the emitted leaf union and not the universal `hcovering` premise. The cascade record is unchanged: at `R=1`, rank 6 forces `720/563`; there rank 7 forces `2640/2003`; all offsets are clear. Feature: third free coordinate beyond the two emitted faces. Forcing: the latest-opening displacement sequence above. Mechanism: same latest-opening mechanism; the uncovered face region is a stored-generator geometry omission, not a new isolation exception.
- **Claim boundary:** the sources support [L] conditional soundness of `tranche_instance` and `h2529_discharged` from their stated premises; they do not establish [L] the band-wide cover. Prior exact geometry accounting covers the stored point only. No claim is made about the number or mechanism of all other omitted regions. No universal G1/G2 classification follows from this witness or tranche join.

## Stable source identity

Hashes were read before and after this inspection; they matched. The 1,256 main/resister emitted-face source hashes and exact union result are inherited from `window2529_reconciliation_v1.md` and its JSON (the prior source-boundary check, not rerun here).

| Input | SHA-256 |
|---|---|
| `LonelyRunnerFresh/Fresh/Band2529Tranche.lean` | `d51b2dbb37f3f943734e0e089fedb907c7420c9c9550e0be15227efb89cf4135` |
| `LonelyRunnerFresh/Fresh/BandWin2529RGrand2.lean` | `de0ac783ecafd0e970a575df12d7893fa0e14f05c123926407e0f7d8731ab990` |
| `LonelyRunnerFresh/Fresh/BandWin2529RSub_0.lean` | `9a54afda0912e4c1a712965187fc80f1dbd34bc6220ad234d7368590df7fd8f5` |
| `LonelyRunnerFresh/Fresh/BandWin2529RSub_10.lean` | `526d812f207781a6f1542e5c3ef6bf0c034ecddc4456f6da9dbb54bb36ac4d39` |
| `LonelyRunnerFresh/Fresh/BandWin2529Grand.lean` | `69b4a10790a5c137eae97a8364fb18d48fdc8ad12ab71dc31fe628bd819b1808` |
| `experiments/n8/bandwin_2529_resister_subgrand_emit_v1.py` | `3c41036ac29d6e7670ecfdce258c25ab06480eab7bbb4dc4f0dd2b2de931c3c2` |
| `experiments/n8/bandwin_2529_split_leaves_v1.json` | `45334049d25ccf70e56284c4484fa77e6faf7e36414a9d50836d8b92e36f1f0e` |
| `experiments/n8/bandwin_2529_pieces_v2.jsonl` | `e95a455f9a0f69c5f496343935f4fd096c4fa95912092705471268d593399c52` |
| `experiments/n8/bandwin_2529_resisters_v1.json` | `23cc06640db3726e1d96bfffe760596997cb196f986a7ac491eba72a973b9040` |
