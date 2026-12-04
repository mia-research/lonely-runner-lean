# ZCodeReviewH1FreshYPairV4_2026_12_04_v1

APPROVE-EXACT-SCOPE

Reviewer: independent ZCode reviewer, fresh context, 2026-12-04. Subjects reviewed, not repaired. No lean, lake, checker script or language server was run. Only existing files were read; nothing else was created or modified. Framework files read for statements: `LonelyRunnerFresh/Fresh/Framework.lean`, `LonelyRunnerFresh/Fresh/Cascade.lean`, `LonelyRunnerFresh/Fresh/Localisation.lean`, `D/ComparableTailFirstMovesV1.lean`, `D/TailKFreshReaderRollingDec3V3.lean` (statement of `actual_K_max_compares_active_readers`, line 70), `D/TailKFreshReaderRollingDec3V8.lean` (statement of `actual_HJK_endpoint_bound`, line 42), `D/TailKCSelectedRawPrefixJoinDec4V6.lean` (full), `D/TailKCSelectedDec4V10.lean` (conclusion shape, lines 60-79).

## 1. Verdict and basis

Both subjects are actual-cascade statements in the contract's sense: every "selected" fact is either an explicit `IsMove` input of the theorem or the actual maximum over active readers extracted from such an input; no selection is ever inferred from an opening identity. Both checked today with exit 0 and printed axioms exactly `[propext, Classical.choice, Quot.sound]` (6 rows endpoint, 3 rows join); both `source_sha256` values in the check records match my `shasum -a 256`. Both public statements are byte-identical to their V3 predecessors (verified by diff: no hunk touches any statement line). Entry history is the c-selected K word with y clear at M and active at N, distinct from the f-selected word and the y-active-MN word; no bound from those words appears.

## 2. Findings

| id | file:line | severity | verbatim quote | why |
|----|-----------|----------|----------------|-----|
| F1 | H1FreshYPairRepairDec4V4Record.json:31 | MINOR | "The statement of fresh_entry_high_facet_endpoint (V3 lines 72-94, V4 lines 74-96) is byte-identical apart from the +2 line offset" | The statement sits at V4 lines 72-94, not 74-96: the +2 header offset is cancelled by `clear_from_phase` shrinking from 7 to 5 body lines at V4 lines 47-51 (diff hunk `46,51c48,51`). Record-only line-number error; the byte-identical claim itself is true (diff shows no statement hunk). |
| F2 | H1FreshYPairRepairDec4V4Record.json:91 | MINOR | "Linter warnings (unused hmMN, hyclearM, hmNP in the endpoint; unused qM, hqMb in the join) are expected" | The join log contains no warning for qM/hqMb; its 8 warnings are on the statement binders `hmK, hcK, hfK, hfc, hcx, hxb', hHlo, hHhi` (join lines 77-80). The endpoint log has 5 warnings, including `hbmem` (76:5) and `hymem` (77:20), which the record does not mention; those two are used only inside `linarith [...]` bracket lists (endpoint lines 95, 99), an info-tree gap, while `hcmem`/`hfmem` are also used term-mode at line 209. Record-only mischaracterization; warnings do not affect exit status. |
| F3 | TailFreshOutsiderYClearMActiveNDec4V4.lean:86-88 | MINOR | "(hN : N=nextOpening b M) (hmMN : IsMove ds M N)" / "(hyclearM : ¬InWay y M)" / "(hP : P=nextOpening y N) (hmNP : IsMove ds N P)" | `hmMN`, `hyclearM` and `hmNP` are carried as premises but never used by the proof body (linter warnings 86:30, 87:5, 88:30 confirm; M<N and N<P come from `lt_nextOpening` of the `InWay` premises at lines 105-106, and y's clearance at P comes from its own `nextOpening` at line 237, not from the clear-at-M entry condition). This is over-hypothesization, not a rule-8 breach: no selection fact is inferred from an identity — the premises are inputs, honestly declared, and the carried `IsMove` inputs make the theorem composable for the join, which passes them. Stated so the owner knows the high-facet endpoint does not in fact need the clear-at-M entry condition. |

No BLOCK or MAJOR findings. Hunt items (a)-(i): all clean, evidence below.

## 3. Hunt items, with evidence

(a) **Selection from opening identity instead of IsMove input / actual maximum — none.** Endpoint: K→M is input `hmK` (line 84); M→N input `hmMN` (86); N→P input `hmNP` (88); the outsider at P is `actual_step_at_no_first_clear hno hPlo hPhi` (line 243) via `isMove_step`, whose source (`LonelyRunnerFresh/Fresh/Cascade.lean:251-261`) takes the maximum with `(ds.filter (fun d => InWay d t)).exists_max_image (fun d => nextOpening d t) hne` — actual maximum over active readers only. The L≤M fact comes from the paid `actual_K_max_compares_active_readers` applied to `hmK` (lines 208-209), not from `M=nextOpening c K`. Opening identities (`nextOpening_eq`, `rw [hM]` etc.) are used only for phases, time order, and definitional transports of input equalities. Join: every selection (outer q at J, K→M `hmK`, M→N with N=nextOpening b M, N-selector z) comes from the producer's explicit fields (TailKCSelectedRawPrefixJoinDec4V6.lean:59-72, 27-32); `q≠y` in the early branch is derived from the clearance input `hyclearM'` (join lines 105-107), not from an identity.

(b) **Non-active readers entering a maximum — none.** `actual_K_max_compares_active_readers` (`TailKFreshReaderRollingDec3V3.lean:70-78`) concludes `nextOpening c K≤nextOpening q K ∧ nextOpening f K≤nextOpening q K` from `hmax c hc hwc, hmax f hf hwf` — only readers with `InWay … K` supplied (here `hcK`, `hfK`). The join's outer maximum premise `nextOpening b J≤nextOpening q J` is the producer's own field.

(c) **Ties / open-closed faces — none dropped.** The weak comparison `nextOpening b J≤nextOpening q J` is retained in the join conclusion (line 69). The high/low split is `b<3*y` vs `le_of_not_gt` giving `3*y≤b`, equality included (join lines 116-130). `clear_of_window` uses the closed window `(N:ℝ)+1/8 ≤ y → y ≤ (N:ℝ)+7/8` (`Localisation.lean:91`), and all travel bounds fed to it are strict, so boundary contacts are handled consistently. The producer's profile disjunctions `(¬InWay c K ∨ ∃ n, …)` and the f-analogue are carried verbatim into the join conclusion (lines 72-75).

(d) **Ratio helper denominator — correct in all 10 calls.** `scaled_gap {a b U V r} (hb : 0<b) (hUV : U<V) (hratio : a/b<r) (hr : 0<r) (hgap : b*(V-U)<1/4) : a*(V-U)<r/4` (lines 32-40). Each call pairs the ratio's denominator with the gap's multiplier: b/y<3 with y*(P-N)<1/4 → r=3 giving b*(P-N)<3/4 (148-151); c/b<1/3 with b*(N-M)<1/4 → c*(N-M)<1/12 (152-155); c/y<1 → c*(P-N)<1/4 (156-159); f/b<1/7 → f*(N-M)<1/28 (164-167); f/c<3/7 → f*(M-K)<3/28 (168-171); f/y<3/7 → f*(P-N)<3/28 (172-175); x/b<1/3 → x*(K-J)<1/12 (176-179) and x*(N-M)<1/12 (184-187); x/c<3/7 → x*(M-K)<3/28 (180-183); x/y<1 → x*(P-N)<1/4 (188-191).

(e) **Phase identities / casts — all derived.** `hbNphase` (192-193), `hcMphase` (198-199), `hfLphase` (216-220), `hxJphase` (230-231) each from `exists_near_int` + `nextOpening_eq` + `field_simp [s.ne']`; `hsplit` identities by `ring` (47-51). None asserted.

(f) **Bounds from the other entry words — absent.** Grep of both subjects for `314`, `3b`, `3 * b`: no hit. `P<328/399` is derived inside the module (see question 3 below), not imported. The handover's other-word bounds (3b<y, P<314/399) appear nowhere.

(g) **Local travel bound as global budget — none.** Every bound is attached to one named move's own gap (`opening_gap hb hwBJ` line 107 etc.) and used only for the clearance window at the single instant P. No move count, no termination, no time budget.

(h) **Conclusion stronger than proved — none.** The endpoint concludes an actual outsider exists (`∃ q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P) ∧ q≠…`, lines 90-94); no lonely claim is made. The join keeps explicit retained outcomes; the low face keeps only `3*y≤b` with no P bound or clearance list (join lines 127-130).

(i) **Imported lemmas hiding banned shapes — none found.** Direct dependencies inspected at statement level: `IsMove`/`InWay`/`nextOpening` (`Framework.lean:121-130`, native definitions; `IsMove`'s second disjunct is exactly the actual maximum over active readers), `isMove_step`/`exists_isMove` (`Cascade.lean:251-271`), `NoFirstClear` (`ComparableTailFirstMovesV1.lean:9-10`, a plain residue-band input), `actual_K_max_compares_active_readers`, `actual_HJK_endpoint_bound` (arithmetic over the named H→J(x)→K(b) openings), `clear_of_window`. The paid producer `TailKCSelectedRawPrefixJoinDec4V6` is reused at its exact checked statement; its own conclusion carries the explicit `IsMove` fields. No density, coverage, supply-demand, recurrence, window floor, clock, budget or literature template enters either subject's statement or proof. Subject greps for `sorry|native_decide|admit|density|coverage|budget|clock|recurrence`: only the required `#print axioms` lines hit.

## 4. The five ALSO-ANSWER questions

**(1) V3 vs V4 public statements.** Identical in both files. Diff of endpoint V3→V4 touches only: header comment/namespace (9-10→9-12), `clear_from_phase` body (46-51→48-51), the tail from `hmaxK` (205→205-209 and 206-208→212-220), `end` line. The statement lines 72-94 are outside every hunk. Diff of join V3→V4 touches only: import line 2, header/namespace (8-9→8-12), opened namespace (16→19), `hraw` qualifier (79→82-83), the `rcases hReturn` pattern (105-106→109-112), the endpoint-call qualifier (112→118-120), `end` (130→138). The statement lines 43-78 (V3) / 46-81 (V4) are outside every hunk. Quote of the join statement change: V3 `rcases hReturn with ⟨M,N,z,hM,hN,hMlo,hMhi,hqbM,hwbM,hmMN,` → V4 `rcases hReturn with ⟨M,N,qM,hM,hN,hMlo,hMhi,hqMb,hwbM,hmMN,`.

**(2) Producer's second disjunct and pattern match.** `TailKCSelectedRawPrefixJoinDec4V6.lean:27-32`, verbatim:
```
(∃ M N q, M=nextOpening c K ∧ N=nextOpening b M ∧
   1/8<M ∧ M<7/8 ∧ q=b ∧ InWay b M ∧ IsMove ds M N ∧
   1/8<N ∧ N<7/8 ∧
   ¬InWay b N ∧ ¬InWay c N ∧ ¬InWay f N ∧ ¬InWay x N ∧ ¬InWay 1 N ∧
   ∃ r∈ds, InWay r N ∧ IsMove ds N (nextOpening r N) ∧
     r≠1 ∧ r≠b ∧ r≠c ∧ r≠f ∧ r≠x)
```
Flattened: 26 fields. The V4 pattern (join lines 111-112) `⟨M,N,qM,hM,hN,hMlo,hMhi,hqMb,hwbM,hmMN,hNlo,hNhi,hbN,hcN,hfN,hxN,h1N,z,hzm,hwz,hmz,hz1,hzb,hzc,hzf,hzx⟩` has exactly 26 binders matching field-for-field in order and types: `qM : ℝ` is the M-selector with `hqMb : qM=b`; `z : ℝ` is the inner N-selector with `hzm : z∈ds`, `hwz : InWay z N`, `hmz : IsMove ds N (nextOpening z N)`, `hz1 : z≠1`, `hzb : z≠b`, `hzc : z≠c`, `hzf : z≠f`, `hzx : z≠x`. V3's 25-name pattern would have bound `z` to the M-selector and shifted every later name by one — the worker's fault account is confirmed by the field count. The first disjunct (producer lines 23-26, 17 fields) matches V4's `hEarly` pattern (join lines 103-104) field-for-field; V4 adds `hqyM : q≠y` derived from `hyclearM'` (lines 105-107), which the join's `FreshAtNOutcome` first disjunct requires. The join's own conclusion additionally requires the y-case disjunction, which V4 constructs itself; nothing is dropped from the producer's content (the `q=b` conjunct's content survives as `IsMove ds M N ∧ N=nextOpening b M`).

**(3) P<328/399 derived inside the module — yes.** Endpoint lines 124-142: `hMbound : M<2869/4332+3/28` from `hKbounds.2` (paid `actual_HJK_endpoint_bound`, whose hypotheses are the named actual H→J(x)→K(b) openings with `InWay` inputs) and `hgapcKM` (c's own gap at its actual `InWay c K`); `hNbound : N<1249/1596` adding `hbMNtime` from b's gap at `InWay b M` with b>19; `hPbound : P<328/399` adding `hPtime` from y's gap at `InWay y N` with y>19/3 (from `hb19`+`hy3`); `hPhi : P<7/8`. Exact identities `2869/4332+3/28+1/76=1249/1596` and `1249/1596+3/76=328/399` re-verified by hand (Fractions). Every ingredient is either an input premise, a paid bound at its exact statement, or a gap of a named move.

**(4) Outsider IsMove from an actual maximum over active readers — yes, in every branch.** Endpoint: `isMove_step ds P` (line 243 → `Cascade.lean:268`, built from `exists_max_image` over `ds.filter (InWay · P)`); the six disequalities are then derived from the six proven clearances (lines 244-249), not assumed. Join first disjunct: the producer's explicit `IsMove ds M (nextOpening q M)` field. Join second disjunct: the producer's explicit `IsMove ds M N` (M→N, landing on b's opening) and `IsMove ds N (nextOpening r N)` (N-selector) fields. No `IsMove` in either subject is inferred from an opening identity.

**(5) Record claims no theorem states.** Two record-level inaccuracies, quoted in findings F1 and F2 (statement cited at "V4 lines 74-96" where no theorem sits; linter-warning list that does not match either log). The record's other checkable claims verified: `actual_K_max_compares_active_readers` declared at `TailKFreshReaderRollingDec3V3.lean:70` ✓; V8 imports V3 ✓; print counts (6 endpoint, 3 join, 5 `TailKCSelectedDec4V10`, 2 `TailKCSelectedRawPrefixJoinDec4V6`) ✓; V3 failure diagnostics (46:8, 49:8, 206:16, 94:45, sorryAx rows) all present in `TailFreshOutsiderYClearMActiveNDec4V3.check_v1.log` ✓; endpoint call argument order (record line 80) matches the V4 signature ✓; `le_of_not_gt` at `TailKFreshReaderRollingDec3V3.lean:58` ✓. The record's status honesty ("FINAL = delivered, UNCOMPILED", PARTIAL complement list) complies with rule 10 and handover lesson language.

## 5. Public theorems — exact scope

### 5.1 `N8Review.TailFreshOutsiderYClearMActiveNDec4V4.fresh_entry_high_facet_endpoint` (lines 72-94)

- **Entry state:** the actual word K --c--> M --b--> N --y--> P on the normalized disparity set `ds`, in the window (1/8, 7/8) at each of K, M, N, P as constructed; y is clear at M and in the way at N (distinct fresh entry).
- **Hypotheses (all supplied/retained):** `NoFirstClear ds`; `∀u∈ds, 1≤u`; memberships b,c,f,x,y∈ds; speed order `19<b`, `3*c<b`, `7*f<3*c`, `7*x<3*c`, `3*x<b`; `1/8<H`, `H<91/228`; the actual prefix `InWay x H, J=nextOpening x H, InWay b J, K=nextOpening b J`; `IsMove ds K (nextOpening c K)` (K→M actual), `M=nextOpening c K`, `InWay b M`, `N=nextOpening b M`, `IsMove ds M N` (M→N actual), `¬InWay y M`, `InWay y N`, `P=nextOpening y N`, `IsMove ds N P` (N→P actual); high facet `b<3*y`.
- **Conclusion:** `1/8<P ∧ P<7/8` (with `P<328/399` derived internally), all six of 1, b, c, f, x, y clear at P, and an actual step at P by a reader outside {1,b,c,f,x,y}: `∃ q∈ds, InWay q P ∧ IsMove ds P (nextOpening q P) ∧ q≠1 ∧ q≠b ∧ q≠c ∧ q≠f ∧ q≠x ∧ q≠y`.
- **IsMove inputs / active-maximum facts making it actual-cascade:** inputs `hmK`, `hmMN`, `hmNP`; active-maximum facts: `actual_K_max_compares_active_readers hmK …` (line 208-209, from the input `IsMove`, over active readers c and f at K, ties retained) used to place f's opening L≤M; and `isMove_step ds P` (line 243) for the outsider, the actual maximum over all active readers at P. Clearances are exact local travel bounds attached to the named moves (b: J→K→N, c: K→M, f: K→L, x: H→J, y: N→P), each ≤ the 3/4 window margin with exact rational margins (f: 1/4, x: 11/21, both < 3/4).
- **Complement:** high facet only; does not say who the outsider is or continue past P; does not claim the branch is reachable; normalized readings only — the physical per-runner join (arrangement, subject, d_min, image, time rescaling, contract item 9) is not supplied.

### 5.2 `N8Review.TailFreshOutsiderYClearMActiveNRawJoinDec4V4.actual_prefix_fresh_y_clear_M_active_N` (lines 46-81)

- **Entry state:** the paid raw-prefix actual word 1/8 --b--> B --c--> C --b--> D --f--> E --b--> F --c--> G --b--> H --x--> J, composed with the paid K producer; additionally a reader y clear at `M=nextOpening c (nextOpening b J)`.
- **Hypotheses (retained):** `NoFirstClear ds`; min-speed; memberships; distinctness `x≠b,c,f,1`; `19<b`, `19/3<c`, `3*c<b`; `1/8<E`, `E<1/3`; the full prefix `InWay`/`IsMove` premise list (lines 54-66); `hfreshC`, `hclearcE`; and `hyclearM : ¬InWay y (nextOpening c (nextOpening b J))`.
- **Conclusion:** `∃ q∈ds, q≠x ∧ q≠1 ∧ InWay q J ∧ IsMove ds J (nextOpening q J) ∧ nextOpening b J≤nextOpening q J ∧ (q=b → ∃ K, K=nextOpening b J ∧ …)` where the K-branch carries b/x/1 clearances, the c and f profile disjunctions, `∃ r∈ds, InWay r K ∧ ∃ hmK : IsMove ds K (nextOpening r K), ∀ hcK hfK, ∃ ratios+bounds, (r=c → FreshAtNOutcome ds b c f x y K)`. `FreshAtNOutcome` = early exit (actual M-step by an outsider ≠ b,c,f,x,1,y) ∨ (actual b-selected M→N with all five old readers clear at N and the actual N-selector z, kept as: z≠y retained; z=y with low face `3*y≤b` (equality included, no further premise); z=y with high face `b<3*y` and the endpoint's `AtPResult` at `P=nextOpening y N`).
- **IsMove inputs / active-maximum facts:** all inherited from the paid producer at its exact statement (`N8Review.TailKCSelectedRawPrefixJoinDec4V6.actual_prefix_c_selected_K_continuation`, lines 82-87): outer q's `IsMove ds J (nextOpening q J)` with weak maximum `nextOpening b J≤nextOpening q J`; `hmK : IsMove ds K (nextOpening r K)`; `IsMove ds M N` with `N=nextOpening b M` plus the named M-selector `qM=b`; the N-selector's `IsMove ds N (nextOpening z N)`; and, in the high face, the endpoint's actual outsider at P (question 4). The `hcK`/`hfK` guard is kept as a `∀` in the conclusion — no profile is invented.
- **Complement:** branch reachability not shown (the q=b and r=c branch conditions remain explicit conditions); low face and z≠y and early-exit branches are retained outcomes, not continued; c or f not active at K remains guarded by the profile disjunctions; no physical per-runner join; no claim past 7/8.

## 6. Declarations and #print axioms inventory

Endpoint `TailFreshOutsiderYClearMActiveNDec4V4.lean` — 6 declarations, 6 print lines (253-258), all present:
- `private theorem opening_gap` (line 22) — print 253 — axioms propext, Classical.choice, Quot.sound
- `private theorem ratio_product` (18) — 254 — same
- `private theorem scaled_gap` (32) — 255 — same
- `private theorem clear_from_phase` (42) — 256 — same
- `private theorem actual_step_at_no_first_clear` (53) — 257 — same
- `theorem fresh_entry_high_facet_endpoint` (72) — 258 — same

Join `TailFreshOutsiderYClearMActiveNRawJoinDec4V4.lean` — 3 declarations, 3 print lines (135-137), all present:
- `private abbrev AtPResult` (22) — 135 — same
- `private abbrev FreshAtNOutcome` (29) — 136 — same
- `theorem actual_prefix_fresh_y_clear_M_active_N` (46) — 137 — same

No sorry, admit, native_decide or new axiom in either file (grep). Check records: endpoint exit 0 (61.8 s), join exit 0 (23.8 s); all printed axioms subsets of {propext, Classical.choice, Quot.sound}.

## 7. Retained supplied premises (summary)

Common: `NoFirstClear ds`; `∀u∈ds, 1≤u`; memberships; the speed-order rationals; the actual word's `InWay` and `IsMove` premises as listed in section 5; y's entry facts. Join only: the B…J prefix premises, `hfreshC`, `hclearcE`, `19/3<c`, `1/8<E`, `E<1/3`, and the c/f profile disjunctions retained inside the conclusion. No premise of the physical/normalization join (contract item 9) is claimed.

## 8. Reviewed hashes (shasum -a 256, computed by this reviewer)

```
25303446b84d6669bc0ce32f747e42ccfec8583c5d809963921b776d4cf29dd7  TailFreshOutsiderYClearMActiveNDec4V4.lean
7ebca84ef44f7a51e3f369549ba7d7f5b83824462a3c5ee5e7a4371be431ae9e  TailFreshOutsiderYClearMActiveNRawJoinDec4V4.lean
```
Both match `source_sha256` in `TailFreshOutsiderYClearMActiveNDec4V4.check_v1.json` and `TailFreshOutsiderYClearMActiveNRawJoinDec4V4.check_v1.json` respectively.

Review scope statement: I read the contract, the three frame files, both subjects in full, both V3 predecessors in full, both diffs, the producer module in full, the record JSON in full, both V4 check logs and check records, the V3 endpoint check log (grep of diagnostics), and the listed framework/paid statements. I did not run the compiler and did not audit below the paid producer's exact statement.
