APPROVE-EXACT-SCOPE

Rules: 1, 6, 7, 8, 13, 15, 16, 18, 22. Independent review, fresh context, of
ClaudeTailAfterXFastReturnDec4CoreV1.lean and ClaudeTailAfterXFastReturnDec4JoinV1.lean.
Reviewer: ZCode, 2026-12-04. Review only; no file created or modified except this one.
No lean, lake or checker script was run; sources were read and reasoned through;
shasum -a 256 and grep were used.

## 1. Findings

| id | file:line | severity | verbatim quote | why |
|----|-----------|----------|----------------|-----|
| (none) | — | — | — | — |

No BLOCK, MAJOR or MINOR finding. Each hunt item came back clear; what was checked:

- (a) selected-from-identity: no IsMove is inferred anywhere. All nine word moves are explicit `IsMove` inputs in both subjects (CoreV1.lean:236-246, JoinV1.lean:40-60) and are returned (CoreV1.lean:247-249, JoinV1.lean:62-64). In JoinV1 the prefix B->C and C->D carry only `hwcB : InWay c B) (hC : C=nextOpening c B` / `hwbC : InWay b C) (hD : D=nextOpening b C` with no IsMove input (JoinV1.lean:38-39) — this is the paid raw-prefix producer shape (`actual_event_ratios`, TailFreshAtEGapRatioDec3V3.lean:44-50, has the same signature) and no selection claim is made from those identities; actuality of the prefix selectors comes from `NoFirstClear`/`choose_actual` (ComparableTailFirstMovesV1.lean:9-10, 31-37), not from identities. Not a finding; recorded as inherited scope.
- (b) circularity: `3*f<c` used at S,T,V,W is derived at CoreV1.lean:268 from the K->L history (`returned_second_excludes_first ... hmK hwcL0`), not assumed and not discharged by anything downstream. `hcb : 3*c<b` remains a supplied hypothesis (CoreV1.lean:231) and is listed as retained.
- (c) non-active readers in a maximum: none. The framework definition quantifies over active readers only (LonelyRunnerFresh/Fresh/Framework.lean:128-131: `forall d' ∈ ds, InWay d' t → nextOpening d' t ≤ t'`, hash-matched canonical copy); `captured_max` (ClaudeTailFreshYRecaptureDec4CoreV2.lean:144-148) and `retained_under_max` (152-155) are `InWay`-guarded.
- (d) ties/faces: `hslow` uses strict `s<3*q`, the dichotomy uses closed `3*q≤r` (CoreV1.lean:160-163, 207-209; RecaptureCoreV2.lean:154, 177); `InWay` is `distInt < 1/8` and `LonelyAt` is `1/8 ≤ distInt`, complementary with no gap (Framework.lean:120-122; Cascade.lean:157).
- (e) ratio denominators: all re-derived by hand — f< c/3, x<7c/45, y<c/6, f<b/9, x<7b/135, y<b/18, x<7f/15, y<f/2; budgets 7/60, 101/168, 1/36, 7/54, 155/252, 1/12, 7/45, 9/14, 1/9, 91/540, 331/504, 5/36, 49/270, 169/252 all re-computed exactly and correct.
- (f) phase identities: every `s*nextOpening s U = N+1/8` is derived via `exists_near_int`/`nextOpening_eq`/`field_simp` (CoreV1.lean:40-57); none asserted.
- (g) cross-word bounds: every budget fed to `b_after_c_step` / `b_return_after_b_then_c` traces to the same word and instant (`chain_c_then_b` CoreV1.lean:506-514 from `c_selected_at_W`; `b_return_after_b_then_c` CoreV1.lean:570-574 from the b->c chain outputs).
- (h) budget-as-global: no step count, time cap or termination premise; every bound is cumulative travel over named steps (e.g. `y*(W-P)<101/168` = 10/21 + 1/8 over P->V->W).
- (i) overstatement: terminal alternatives are kept disjunctive (`LonelyAt ... ∨ ∃ r∈ds, ...`) throughout; nothing claims lonely alone. Join strengthens lonely W only to `LonelyAt ds W ∧ 7/8≤W` (JoinV1.lean:73, 98-104).
- (j) banned imports: dependencies are RecaptureCoreV2 (Common38, paid), NativeMapCoreV1 (checked exit 0, 14 standard-axiom prints), TailThirdHandoverV2, ClaudeTailKFReturnDec4JoinV2, TailFreshAtEGapRatioDec3V3, TailKFreshReaderRollingDec3V4, ComparableTailFirstMovesV1, TailFreshOutsiderRollingDec3EntryV4/V5 — all with exit-0 check records today; no density, coverage, recurrence, window floor, clock or budget premise found in any statement the subjects consume. `NoFirstClear` (ComparableTailFirstMovesV1.lean:9-10, `∀ R, 1 ≤ R → R ≤ 7 → ¬ LonelyAt ds (R/8)`) is a supplied paid raw-prefix premise, listed below; it is not used by any CoreV1 theorem.
- Framework hashes of the canonical copies I read match the check records' canonical_dependencies (Framework 092893c3..., Cascade 12651793..., Localisation 92c5e69a...).
- Declaration completeness: CoreV1 has 20 declarations (7 private: opening_gap, own_phase, ratio_travel, ratio_travel_le, clear_after_phase, recapture_window, int_step; 13 public) and 20 `#print axioms` lines (CoreV1.lean:578-597); check record has exactly 20 axiom rows, all propext/Classical.choice/Quot.sound, exit 0. JoinV1 has 1 declaration and 1 print (JoinV1.lean:109); check record exit 0, standard axioms. No sorry/admit/native_decide/axiom (grep clean). On-disk SHA-256 of both subjects and of every quoted dependency matches its check record.

## 2. Per-public-theorem scope (CoreV1, namespace N8Review.ClaudeTailAfterXFastReturnDec4CoreV1)

Approval evidence per theorem: IsMove inputs and active-maximum facts are named; "AM" = active-maximum fact consumed.

1. `f_clear_at_T` (CoreV1.lean:97-109). Not a cascade statement: phase/clearance lemma. Entry: after c's step S->T. Hypotheses: 0<c, 0<f, 3f<c, InWay f R, S=nextOpening f R, InWay c S, T=nextOpening c S. Conclusion: ∃kf, f*S=kf+1/8 ∧ S<T ∧ c*(T-S)<1/4 ∧ f*(T-S)<1/12 ∧ ¬InWay f T. No IsMove input. Complement: none.
2. `old_reader_return_in_slow_step` (114-135). Generic recapture map. Hypotheses: 0<s, 0<q, A<B<C, s*A=k+1/8, s*(B-A)<1/12, q*(C-B)<1/4, InWay s C. Conclusion: ∃m, k+1≤m ∧ s*nextOpening s C=m+1/8 ∧ 3/4<s*(C-A) ∧ 2/3<s*(C-B) ∧ 8*q<3*s ∧ C<nextOpening s C ∧ s*(nextOpening s C-C)<1/4. No IsMove input; the activity premise InWay s C is the branch condition, kept conditional. Complement: occurrence of the branch not derived.
3. `retained_with_budget` (139-146). Retention arithmetic; no IsMove; phases and cumulative travel all named.
4. `selected_step_retains2` (150-190). IsMove input: `hm : IsMove ds A B` with `hwq : InWay q A`. AM: `retained_under_max` (RecaptureCoreV2.lean:152, via `captured_max` on hm, InWay-guarded) and `selected_step_dichotomy` (RecaptureCoreV2.lean:171, applied to hm). Conclusion: opening gap, q/s1/s2 clearance from named phases and budgets, all-active `s<3*q` clearance, lonely-or-next-selector with closed `3*q≤r` and r∉{q,s1,s2}.
5. `selected_step_retains3` (193-223). Same with three named readers.
6. `actual_word_f_return_at_V` (227-299). The main theorem. IsMove inputs: hmK..hmVW, all nine K->L->M->N->P->R->S->T->V->W, each returned (247-249). AM: `returned_second_excludes_first` applied to hmK derives 3*f<c (268; TailThirdHandoverV2.lean:46-50, paid); `actual_word_fresh_x` (NativeMapCoreV1.lean:299-325, checked) consumes hmK and hmT and returns the V-state incl. its dichotomy; `selected_step_retains2` consumes hmVW (284-292). Supplied premises retained: b,c,f,x,y ∈ ds; hmin; 19<b; 3*c<b; 15*x<7*f; 3*x<b; 1/8<H<91/228; InWay x H, InWay b J, InWay c K, InWay f K; InWay c L, InWay b M, InWay y N, InWay c P, InWay f R, InWay c S; opening identities H..W; ¬InWay x S; InWay x T; branch premise InWay f V. Conclusion: the 9 moves; ∃kf mf k ny, 3f<c, 14y<15x, 1/8<W, P<V, V<W, f*S=kf+1/8, f*(T-S)<1/12, ¬InWay f T, kf+1≤mf, 3/4<f*(V-S), 2/3<f*(V-T), 8x<3f, f*W=mf+1/8, f*(W-V)<1/4, x*V=k+1/8, y*P=ny+1/8, x*(W-V)<7/60, y*(W-P)<101/168, ¬InWay f/x/y W, 1-retention, ∀s∈ds InWay s V → s<3f → ¬InWay s W, lonely-or-outsider at W. Complement: f-clear-at-V and f-in-way-at-V-with-another-selector branches; branch occurrence; assembled tree.
7. `c_selected_at_W` (302-333). IsMove input: hmWZ with InWay c W. AM: selected_step_retains3's retained_under_max/dichotomy. No c history used.
8. `b_after_c_step` (337-376). IsMove input: hmZQ with InWay b Z. AM: as above; c cleared from c's own phase at Z (supplied hcZ). Budgets gf/gx/gy and sums SUPPLIED by the caller.
9. `b_selected_at_W` (380-425). IsMove input: hmWZ with InWay b W. AM: retained_under_max clears c (c<3b); dichotomy with `(r=c → ¬InWay c W)` derived by contradiction (413-422).
10. `c_fresh_at_b_opening` (429-486). IsMove input: hmZQ with ¬InWay c W, InWay c Z. AM: slow_entry_after_fast_step (NativeMapCoreV1.lean:98-132, instance (b,c,W,Z,Q)); c's entry strip and 1/2<b*(Q-Z), (InWay b Q → 3/4<b*(Q-Z)) from it.
11. `chain_c_then_b` (490-516). IsMove inputs: hmWZ, hmZQ. Budgets from c_selected_at_W (same word).
12. `chain_b_then_c` (520-550). IsMove inputs: hmWZ, hmZQ. ¬InWay c W derived via b_selected_at_W's retention (543).
13. `b_return_after_b_then_c` (554-576). IsMove input: hmQQ' with InWay b Q, c's phase c*Q=kc+1/8 supplied, budgets f<1/9, x<91/540, y<331/504 supplied (the b->c chain's own outputs). Note: the forcing 3/4<b*(Q-Z) under InWay b Q lives in chain_b_then_c (533), not in this theorem; the report's row "needs b(Q − Z) > 3/4" states this correctly.

JoinV1, namespace N8Review.ClaudeTailAfterXFastReturnDec4JoinV1:
14. `actual_word_after_x_f_return_join` (JoinV1.lean:30-107). IsMove inputs: hmDE..hmJK (six prefix moves, 40-48) plus the nine word moves (50-60), all returned (62-64). AM: `actual_event_ratios` (7f<3c), `actual_bcf_history_b_return_forces_late_x` (3x<b, TailFreshOutsiderRollingDec3EntryV4.lean:26-35, checked), `actual_history_fresh_returns_separate_from_x` (15x<7f, TailKFreshReaderRollingDec3V4.lean:38-50, checked), `actual_H_window` (1/8<H<91/228, ClaudeTailKFReturnDec4JoinV2.lean:69-71, paid), CoreV1 theorem 6, and `tail_state_excludes_lonely` (ClaudeTailKFReturnDec4JoinV2.lean:63-65) to keep a lonely W only at 7/8≤W. Supplied premises retained: NoFirstClear ds; 19<b; 19/3<c; 1/8<E<1/3; x≠b,c,f,1; prefix InWay facts (c at B, b at C, f at D, b at E, c at F, b at G, x at H, b at J, c at K, f at K); opening identities B..W; ¬InWay f C; ¬InWay c E; ¬InWay x S; InWay x T; branch premise InWay f V. Inherited scope: B->C and C->D carry no IsMove (paid raw-prefix shape). Complement: as §6 of the report plus the prefix identities.

## 3. Brief questions

(1) No. The only return law applied to f is `old_reader_return_in_slow_step` (CoreV1.lean:276-277); its activity premise is `hwC : InWay s C` instantiated to `hwfV : InWay f V` (activity at V, not T), and its phase premise is f's own phase at S. `f_clear_at_T` concludes `¬InWay f T` (CoreV1.lean:100-101). No theorem applies a law needing f active at T.

(2) Yes. Every retained-clearance conclusion names its measuring phase: f at W from f*W=mf+1/8 (CoreV1.lean:253); x at W from x*V=k+1/8 with x*(W-V)<7/60 (254); y at W from y*P=ny+1/8 with y*(W-P)<101/168 (254); c at Q from c*Z=mc+1/8 (343, 363-365); c at Q' from c*Q=kc+1/8 (560); f at T from f*S=kf+1/8 (100).

(3) No. Every mathematical claim in the record maps to a stated bound or disjunct: "f(T-S) < 1/12" (CoreV1.lean:100), "8x < 3f" (119), "b only by recapture b(Q-Z)>3/4" (533), budgets 1/9, 91/540, 331/504 (500), 5/36, 49/270, 169/252 (563-564). The record's staging lines ("DRAFT (not compiled, no credit claimed)", "checks queued", "sha256 owed to root") were true at its write time (09:46) and are superseded by the 10:46 check records; per the handover, source status prose is immutable historical staging text and check records govern acceptance.

(4) Branches of the prose case tree with no Lean theorem: (i) the assembled tree itself is not one Lean theorem (report §6.6; CoreV1's continuations are separate theorems); (ii) continuation after an anchor/outsider selector at W, Z, Q or Q' — these appear only as terminal disjuncts (e.g. CoreV1.lean:258-259, 315-317), no theorem continues past them; (iii) the two sibling f-at-V branches: f clear at V (report §6.1) and f in way at V with another selector r' (report §6.2, "Not analysed"); (iv) strip occupancy of c's entry at Z (report §6.5, undecided). Also outside any theorem: occurrence/reachability of the branch premise InWay f V, and the prefix identities' actuality beyond the paid raw-prefix scope.

## 4. Reviewed hashes (shasum -a 256)

Subjects (each equals its check_v1.json source_sha256):
- ClaudeTailAfterXFastReturnDec4CoreV1.lean
  1eba28f46064fc772e81e8ae3cee5baf2aad192e848d9cde67f04dc3eaaff12f
- ClaudeTailAfterXFastReturnDec4JoinV1.lean
  b842474c96b96adc3c2e188196edb11478eeee1b92e53eb7bc4970f4848165c3

Dependencies read/quoted (each equals its record hash in the Join check record):
- ClaudeTailNativeRecaptureMapDec4CoreV1.lean ed37f3e058132401f0aa1da4ec0cbc8569e6bffe59646b3825ac8f68649407e3 (own check record exit 0, 14 standard-axiom prints)
- ClaudeTailFreshYRecaptureDec4CoreV2.lean e199f49353841004a30ac733213d672765ffa40af9d651628a0a56988a270c07
- TailThirdHandoverV2.lean 11381f148dde5ad936d970ff148219e7ec03e8289562fc1b0ebe6544aa0cab2e
- ClaudeTailKFReturnDec4JoinV2.lean 842af00789dcf8442dd807d2c2bf3a6ab0d21d43e6ed092fad39f21dc48a8703
- TailFreshAtEGapRatioDec3V3.lean efa5700eba0398da9fb6eec877d00b1acad9a1c0de4890b3f7be4e30978ef593
- TailKFreshReaderRollingDec3V4.lean 7dd0cd3bf32068cadf1328eb6e89cf9616ccff17dc233610f187b3fdb7af00b8
- ComparableTailFirstMovesV1.lean d2c6be5199109469ce285d7f77a6ea2a0eede64e2663a5172b8758fc400c7293
- TailFreshOutsiderRollingDec3EntryV4.lean 1e46457be389a737366343bebf5e5af854019e0f59385dac2af99ec4dfb1d4b0
- TailReturningBRollingDec3EntryV5.lean feea8198c3f74c20dd0977a44b8340bdb6598e7d371b196ebe892d407fa590c5

Canonical framework copies read (match check records' canonical_dependencies):
- LonelyRunnerFresh/Fresh/Framework.lean 092893c31215d45d238c8231d9c0a5b67dcbc53a9b90e4ab8036a0c36acf5d33
- LonelyRunnerFresh/Fresh/Cascade.lean 12651793fb4eb39c57641507fd874c94f32297fb8e5c9ea256a15a9ff8b2eb0f
- LonelyRunnerFresh/Fresh/Localisation.lean 92c5e69aa07114ebd7cf11221ed3ddba35fba7bbc0d83da4d266d0cd428e9b60

## 5. Verdict basis and scope limit

APPROVE-EXACT-SCOPE: both modules check (exit 0, axioms ⊆ {propext, Classical.choice, Quot.sound}, declarations complete including private helpers, hashes bound); every public statement is an actual-cascade statement in the sense of rule 8 — explicit IsMove inputs, taken and returned, with active-only maxima via the InWay-guarded framework definition and the paid/check imported laws named above; all arithmetic re-derived by hand and correct; no circular premise discharge; complements honestly stated (case tree is prose, branch occurrence and the f-at-V sibling branches are open). Approved exactly at this scope: conditional tail continuations on the named word with the retained premises listed in §2; no universal membership, no physical assembly, no branch occurrence, no assembled tree is claimed by this approval.
