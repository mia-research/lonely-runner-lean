# ClaudeTailKFReturnDec4 — f selected at K, c active at L (ReportV1)

Rules: 1, 7, 8, 9, 13, 15, 16, 18, 22. Claude, 2026-12-04, Actual Remaining Work item 1, task RW1-K-F-SELECTED-C-RETURN.

Grade: **DRAFT**. Report-only; nothing here is compiled, and root is the sole compiler.

## 0. Reload and drift gate

Read this run: the owner anchor, RULES_n8_v5, Actual Remaining Work v4, and the ACTIVE_WORKFLOW entries for RW1-K-*, NATIVE-ANCHORS and RW3.

Reused, with signatures read from source:

| item | source | what it supplies here |
|---|---|---|
| raw-prefix call pattern | `TailKFreshReaderRollingDec3JoinV6` | the order of paid calls in the join |
| `returned_second_excludes_first` | `TailThirdHandoverV2` | if the selected reader's own opening finds the other reader in the way, then 3·selected < other, and the selected reader is clear at the other's opening |
| `actual_K_max_compares_active_readers` | `TailKFreshReaderRollingDec3V3` | the weak maximum of the actual move |
| `actual_HJK_endpoint_bound` | `TailKFreshReaderRollingDec3V8` | 1/8 < K < 2869/4332 |
| prefix ratios | `actual_event_ratios`, `actual_bcf_history_b_return_forces_late_x`, `actual_history_fresh_returns_separate_from_x` | 7f < 3c, 3x < b, 15x < 7f |

V8's check log on disk shows the standard three axioms. Its acceptance record was not located; if V8 is not accepted, the import must be re-pointed.

Disjointness: the H1 worker owns c clear at L, which is `TailKFSelectedClearLDec4V1`'s first face. That module leaves the face 3f < c explicit. This package is that face: it starts from c in way at L.

## 1. Entry (actual)

1. Raw prefix B…J (as in JoinV6).
2. b is selected at J: `K = nextOpening b J`, `IsMove ds J K`.
3. c and f are both in way at K.
4. The actual maximum at K selects f: `IsMove ds K (nextOpening f K)`.
5. `L = nextOpening f K`, and c is in way at L.

## 2. What c's actual return forces (derivation)

**(a) Speed relation.** At K, f is selected while c is in way, and c is in way again at f's own opening L. The paid returned-second law gives **3f < c**: c must cross from its own opening to the next way-window, more than 3/4 of its period, while f covers less than 1/4. The law's second conjunct gives **f clear at M = nextOpening c L**. The boundary c = 3f is excluded strictly by the law; it is not a tie case here.

**(b) Clearances at L.**
- f is clear: L is its own opening.
- x is clear: x·(L−J) = x·(K−J) + x·(L−K) < 1/12 + 7/60 = 1/5. Here x/b < 1/3 with b·(K−J) < 1/4, and x/f < 7/15 with f·(L−K) < 1/4.
- The anchor 1 is clear: 1/8 < L < 2869/4332 + 7/60 < 7/8, with L−K < (1/4)/f < 7/60 because f > 15/7.
- c is in way at L, which is the renewed blocker; b is not determined at L.

**(c) Actual selector at L.** Because c is in way, the move from L exists with no tail premise. Its reader q attains the maximum over the active readers only, and **M ≤ nextOpening q L** is retained (non-strict, so ties are kept). The cases are on q:

1. **q outside {b,c,f,x,1}:** an actual outsider at L.
2. **q = b:** take N = nextOpening b L, with N−L < 1/76.
   - c is clear at N by the paid returned-second law: otherwise 3b < c, which contradicts 3c < b.
   - f is clear: f·(N−L) < 1/28 from its phase at L.
   - x is clear: 1/5 + 1/12 < 3/4.
   - 1 is clear: N < 2869/4332 + 7/60 + 1/76 < 7/8.
   - So at N the cascade is lonely, or an outsider r ∉ {1,b,c,f,x} is selected.
3. **q = c:** the move is L → M, with M−L < (1/4)/c < 7/180 since c > 3f > 45/7.
   - At M, c is clear (own opening) and f is clear (paid law, part (a)).
   - x is clear: x·(M−J) < 1/5 + 7/180 = 43/180, using x/c < 7/45 from 45x < 21f < 7c.
   - 1 is clear: M < 2869/4332 + 7/60 + 7/180 < 7/8.
   - At M the cascade is lonely, or an outsider is selected, or b is selected. In the b case, N = nextOpening b M, and all five named readers are clear at N:
     - c: phase at M plus c·(N−M) < 1/12;
     - f: phase at L plus f·(M−L) + f·(N−M) < 1/12 + 1/28;
     - x: 43/180 + 1/12 < 3/4;
     - b: own opening;
     - 1: N < 7/8.
   - So at N the cascade is lonely or an outsider is selected.

**(d) Lonely alternatives.** Every lonely alternative is at an instant in (1/8, 7/8). The core theorem records them explicitly. Under the chosen tail state `NoFirstClear` (a hypothesis of the join, not asserted), `tail_state_excludes_lonely` rules them out.

**Result.** In this branch, c's return at L is followed within at most two further actual moves (L→N, or L→M→N) by an actual selection of a reader outside {1,b,c,f,x}, at L, M or N. Alternatively the cascade is lonely at M or N. All named clearances are derived from this history.

## 3. Modules

**`ClaudeTailKFReturnDec4CoreV1.lean`**
- Imports `TailKFreshReaderRollingDec3V8`.
- Declarations: `opening_gap` (private), `step_or_lonely` (private) and `f_selected_K_c_active_L_continues`, each with `#print axioms`.
- The core theorem's premises are:
  - membership of b, c, f, x and `hmin`;
  - b > 19, 3c < b, 7f < 3c, 15x < 7f, 3x < b;
  - 1/8 < H < 91/228;
  - the actual openings H→J(x)→K(b);
  - c and f active at K, the f move at K, and c active at L.
- No `NoFirstClear` is used.

**`ClaudeTailKFReturnDec4JoinV1.lean`**
- Declarations: `opening_gap` (private), `tail_state_excludes_lonely`, `actual_H_window` and `actual_prefix_f_selected_c_active_L_join`, each with `#print axioms`.
- The join takes the raw prefix (B…J as in JoinV6) plus the actual J→K, K→L and c-at-L facts.
- It derives 7f < 3c, 3x < b, 15x < 7f and 1/8 < H < 91/228. The H bound is local named travel: E < 1/3, then E→F via b, F→G via c, G→H via b, giving 1/3 + 1/76 + 3/76 + 1/76 = 91/228.
- It then applies the core theorem.
- Difference from JoinV6's hypothesis list: the B construction hypotheses (`hwbT`, `hB`, `hmTB`, `hmBC`) are not needed. `hfreshC` is taken in the form `¬InWay f C`, which JoinV6 derives from those hypotheses with `simpa`. Removing hypotheses only widens the theorem.

## 4. Exceptions (rule 22)

| exception | (i) feature | (ii) forcing | (iii) mechanism |
|---|---|---|---|
| tie `nextOpening b L = M`, or another reader's opening equal to M | weak maximum | the actual move's reader is whichever the step selects; every case is covered by the split on q | same |
| b in way at L but not selected | its opening is below the selected one | it does not enter the move; if the outsider is selected at L, its later behaviour is outside this package | same (only the active maximum counts) |
| q = b at L while c is active | b's opening ≥ M | returned-second law clears c at N | same law as the H1 face |
| q = c at L (c's renewed opening is the maximum) | M ≥ every active opening | f is cleared at M by the K-step law; x and 1 by local travel | same law applied at K, with the result used at M |
| c = 3f boundary | | excluded strictly by the paid law | not a case |

None is marked not understood inside this branch.

## 5. Unresolved complement (explicit)

- The behaviour of the actual outsider after L, M or N (the next handover) is not resolved here. It is the same open frontier as the H1 face and the c-selected branch.
- The c-clear-at-L face belongs to the H1 worker.
- Also not covered: exactly one of c, f active at K; q ≠ b at J; and the r ≠ c, f outsider-selected-at-K branch.
- Reachability of this branch is not proved; its premises are consistent with the derived ratios: 3f < c < b/3 and 15x < 7f.
- `NoFirstClear` remains a conditional chosen tail state; the core does not use it.
- No Root1 Y-guard statement is made; Root1Domain is wholly paid by Common26.
- Other admissible domains and the global physical n=8 result remain unproved.

## 6. Frame

Every instant is an actual selected opening (L, M, N) or a recorded lonely instant. The selector at each instant is the actual maximum over the active readers only, with ties kept. Clearances come from named own-opening phases and local travel bounds. There is no budget, clock, window floor, density or coverage; no counting tool is used, so there is no PROVISIONAL tag.

## 7. Owed

- Root compile: CoreV1, then JoinV1. Expected axioms ⊆ {propext, Classical.choice, Quot.sound}; this is unverified.
- Root confirms that V8 is an accepted import.
- Independent maths and frame review.
