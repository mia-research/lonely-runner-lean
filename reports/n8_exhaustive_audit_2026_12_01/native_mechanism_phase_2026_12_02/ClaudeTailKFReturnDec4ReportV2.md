# ClaudeTailKFReturnDec4 — f selected at K, c active at L (ReportV2)

Rules: 1, 7, 8, 13, 15, 16, 18, 22. Claude, 2026-12-04, task RW1-K-F-SELECTED-C-RETURN.

Grade: **DRAFT**. Report-only; nothing here is compiled, and root is the sole serial compiler.

## 0. Status of V1 and what V2 changes

- **CoreV1** failed on the root compile (`ClaudeTailKFReturnDec4CoreV1.check_v1.log`). Line 196 (`hxMphase`, full-context `nlinarith`) exhausted 800000 heartbeats, and a follow-on `whnf` timeout was reported at the theorem header (line 66). Both private footprints printed the standard three axioms; the public theorem is not accepted. The independent maths and frame review approved the branch, with no counterexample.
- **JoinV1** was not compiled.
- Both V1 sources are preserved unchanged.

**Diagnosis.** `maxHeartbeats` is a per-declaration budget. V1 put the whole derivation, about forty full-context `nlinarith` calls, into one declaration.

**V2 fix: proof engineering only. Statements, hypotheses, the active-only maxima, ties and the conclusion are unchanged.** The global heartbeat limit is not raised (it stays 800000).

Small private helpers, each with `#print axioms`:

| helper | statement | proof |
|---|---|---|
| `opening_gap` | own-opening gap < 1/4 | plain `field_simp`; `linarith only` |
| `own_phase` | `s·nextOpening s U = N + 1/8` | `exists_near_int`, plain `field_simp` |
| `ratio_travel` | `A < B`, `a < ρs`, `s(B−A) < g` ⇒ `a(B−A) < ρg` | two monotonicity steps, `linarith only` |
| `gap_time` | `s(B−A) < 1/4`, `1/4 < g·s` ⇒ `B − A < g` | `linarith only` |
| `clear_after_phase` | explicit `A < B`, phase at A, travel < 3/4 ⇒ clear at B | `clear_of_window`, `linarith only` |
| `one_clear` | the anchor 1 is clear inside (1/8, 7/8) | |
| `step_or_lonely`, `resolve_at` | lonely, or the actual move's maximiser; with all five named readers clear, lonely or an outsider | |
| `branch_b_at_L`, `branch_c_at_L` | the two continuation branches as separate declarations | |

Other changes:
- All V1 phase identities proved by `nlinarith` (`x·M = …`, `c·N = …`, `f·N = …`, `x·N = …`) are removed. Phases now come from `own_phase`, and `linarith only [phase, travel]` expands the products itself.
- Every arithmetic step is `linarith only [...]`, with explicit endpoints (`A < B` facts) built before any `mul_pos` or `sub_pos`.
- `field_simp` appears only inside `opening_gap` and `own_phase`.

## 1. Mathematics (unchanged from V1)

**Entry:**
1. Raw B…J prefix.
2. b is selected at J: `K = nextOpening b J`.
3. c and f are both in way at K.
4. The actual maximum at K selects f.
5. `L = nextOpening f K`, and c is in way at L.

**Derived:**
- **Speed relation (paid returned-second law at K):** 3f < c strictly, and f is clear at `M = nextOpening c L`.
- **At L:**
  - f is clear (own opening);
  - x is clear: x·(L−J) < 1/12 + 7/60 = 1/5;
  - 1 is clear: L < 2869/4332 + 7/60 < 7/8;
  - c is in way, which is the renewed blocker.
- **Actual L selector** (the move exists because c is active). The maximum is over active readers only, with `M ≤ nextOpening q L` retained:
  - **q is an outsider:** an outsider is selected at L.
  - **q = b:** take `N = nextOpening b L`.
    - c is clear at N by the paid law (3b < c is impossible).
    - f is clear: f·(N−L) < 1/28.
    - x is clear: 1/5 + 1/12.
    - 1 is clear: N < 2869/4332 + 7/60 + 1/76 < 7/8.
    - So N is lonely or selects an outsider.
  - **q = c:** the move is L → M, with M − L < 7/180 since c > 45/7.
    - At M: c clear (own opening), f clear (paid), x clear (43/180), 1 clear.
    - Then M is lonely, or selects an outsider, or selects b. In the b case, `N = nextOpening b M`, and all five named readers are clear at N:
      - c: 1/12 after its own opening;
      - f: 1/12 + 1/28 after L;
      - x: 43/180 + 1/12;
      - b: own opening;
      - 1: N < 7/8.
    - So N is lonely or selects an outsider.
- **Join derivation of the core's premises:**
  - 7f < 3c, 3x < b and 15x < 7f come from the paid prefix laws, as in JoinV6.
  - 1/8 < H < 91/228 comes from E < 1/3 plus the own-opening gaps of b, c and b: 1/76 + 3/76 + 1/76.
  - Under the chosen tail state `NoFirstClear`, a hypothesis of the join, `tail_state_excludes_lonely` removes every lonely alternative.

## 2. Modules

| file | imports | declarations (`#print axioms` on each) |
|---|---|---|
| `ClaudeTailKFReturnDec4CoreV2.lean` | `TailKFreshReaderRollingDec3V8` | 10 private helpers and `f_selected_K_c_active_L_continues` |
| `ClaudeTailKFReturnDec4JoinV2.lean` | `ClaudeTailKFReturnDec4CoreV2`, `TailReturningBRollingDec3EntryV5`, `TailFreshAtEGapRatioDec3V3`, `TailKFreshReaderRollingDec3V4` | private `opening_gap` and `gap_time`; `tail_state_excludes_lonely`, `actual_H_window`, `actual_prefix_f_selected_c_active_L_join` |

The V8 dependency is unchanged: `actual_HJK_endpoint_bound`. V8's check log shows the standard three axioms; root to confirm acceptance.

## 3. Exceptions (rule 22), unchanged

| exception | (i) feature | (ii) forcing | (iii) mechanism |
|---|---|---|---|
| ties at L | weak maximum | covered by the split on the actual q | same |
| b in way at L but not selected | its opening is below the selected one | does not enter the move | same |
| q = b at L while c is active | | the paid returned-second law clears c at N | same law as the H1 face |
| q = c at L | | f is cleared at M by the K-step law | same |
| c = 3f | | excluded strictly | not a case |

Nothing in this branch is marked not understood.

## 4. Unresolved complement, unchanged

- The outsider's continuation after L, M or N.
- The c-clear-at-L face (H1); c selected at K (H1); exactly one of c, f active at K (ZCode).
- q ≠ b at J.
- Reachability of this branch is not proved.
- `NoFirstClear` remains a conditional tail state; the core does not use it.
- Other admissible domains and the global physical n=8 result.

## 5. Frame, unchanged

Every instant is an actual selected opening, or a recorded lonely instant. Maxima are over active readers only, with ties kept. Clearances come from named local travel. There is no budget, clock, window floor, density, coverage, counting tool, invented floor or profile guard.

## 6. Owed

- Root serial compile: CoreV2, then JoinV2. Expected axioms ⊆ {propext, Classical.choice, Quot.sound}; this is unverified.
- Root confirms that V8 is an accepted import.
