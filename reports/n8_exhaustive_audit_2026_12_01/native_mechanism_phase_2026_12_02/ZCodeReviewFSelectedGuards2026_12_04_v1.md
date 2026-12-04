APPROVE-EXACT-SCOPE

Independent review, fresh context, of TailFSelectedPremiseDischargeDec4V5.lean, TailFSelectedRecaptureAdapterDec4V3.lean, TailFSelectedFreshFAfterCAdapterDec4V3.lean, per ZCodeBriefReviewFSelectedGuards2026_12_04_v1.txt. Frame files read in full (OWNER_FRAMEWORK_ANCHOR_v1, RULES_n8_v5, COMPREHENSIVE_HANDOVER_2026_12_04_v13). No lean/lake/checker run; no existing file modified; only this file created.

## Findings table

| id | file:line | severity | verbatim quote | why |
|----|-----------|----------|----------------|-----|
| F1 | TailFSelectedPremiseDischargeDec4V5.lean:57 | MINOR | `(hmTB : IsMove ds (1/8) B)` | Supplied IsMove premise never used in the proof body (lines 91-148) and absent from the target join's signature; check log confirms linter warning `unused variable 'hmTB'`. Same unused premise at TailFSelectedRecaptureAdapterDec4V3.lean:59 (same quote) and Threaded through unused at TailFSelectedFreshFAfterCAdapterDec4V3.lean:63 (`hno hmin hbmem hcmem hfmem hxmem hymem hwB hB hmTB`). Statements demand a first actual selected move that the discharge does not consume; not unsound, but it inflates the supplied-premise surface callers must carry. |
| F2 | TailFSelectedPremiseDischargeDec4V5.lean:37 | MINOR | `(hb : 0<b) (hc : 0<c) (hcmem : c∈ds)` | Private helper `first_b_return_ratio` takes `hcmem : c∈ds` but its proof (lines 38-44) never uses it; check log confirms `unused variable 'hcmem'`. Duplicated identically at TailFSelectedRecaptureAdapterDec4V3.lean:38. Harmless; note for scope hygiene. |

No BLOCK or MAJOR findings. Hunt items (a)-(j): no hit found. Specifically checked and clear:
- (a) No selectedness inferred from an opening identity: every IsMove in a subject conclusion is a supplied input returned unchanged, or comes from the paid chain's `isMove_step`/explicit IsMove inputs (`ZCodeTailKOneActiveDec4CoreV2.lean:131-136 actual_max_opening`, `TailThirdHandoverV2.lean:37-42 captured_max` both unpack the IsMove structure `∀ d' ∈ ds, InWay d' t → nextOpening d' t ≤ t'`, maximum over active readers only, per `LonelyRunnerFresh/Fresh/Framework.lean:128-130`).
- (b) No circularity: the four discharged guards (19<b, 19/3<c, 3c<b, 1/8<E<1/3) are derived from raw-prefix facts only; `3c<b` comes from `first_b_return_ratio` (V5:95), `7f<3c` from `actual_event_ratios` (V5:100), the separation and floors from those plus InWay/identity inputs. No bounded q/K chooser is imported or referenced. The retained raw activity facts `hfreshC`/`hclearcE` remain supplied, matching the claimed discharge scope.
- (c)-(f) Maximums enter only through IsMove unpacking; ties and strict/closed faces retained (`M≤nextOpening q L`, `M≤N`, `3*c≤r`, `3*f≤r`, `7/8≤R`, strict `InWay` `<1/8`); ratio denominators correct (1/12 from 3c<b, 1/28 and 3/28 from 7f<3c in CoreV2; 7/180, 7/540, 7/60 from 45/7<c, 135/7<b, 15/7<f; 2489/7560 sum checked, <1/3); all phase identities derived via `own_opening_phase` from `exists_near_int`/`nextOpening_eq`.
- (g) No cross-word bound transfer: `3f<c` is derived at the same f-selected-K / c-active-K-and-L word by `returned_second_excludes_first` (TailThirdHandoverV2.lean:46-51) with the explicit IsMove input `hmKL`; the paid core derives the identical bound internally by the same call (ClaudeTailKFReturnDec4CoreV2.lean:266-268), so word and bound agree.
- (h) All travel bounds are local to named instants; no global time/move budget appears.
- (i) Conclusions are not strengthened: lonely always appears only inside `LonelyAt ds R/S ∧ 7/8≤R/S ∨ ∃ r…` disjunctions; the NoFirstClear-based lonely exclusion applies only strictly inside (1/8,7/8) (`tail_state_excludes_lonely`, JoinV2:63-66). Doc comments match ("including its outsider/tie cases").
- (j) Imports are the paid cascade/localisation modules and the accepted joins; NoFirstClear is a hypothesis, not derived from a window floor; no density/coverage/recurrence/clock/budget/template module is imported by any subject.

## Public theorems: exact scope

### 1. N8Review.TailFSelectedPremiseDischargeDec4V5.actual_prefix_f_selected_c_active_L_discharge_guards (V5:51-90)
Entry state: actual word (1/8) → B → C → D → E → F → G → H → J → K with B=nextOpening b (1/8), C=nextOpening c B, D=nextOpening b C, E=nextOpening f D, F=nextOpening b E, G=nextOpening c F, H=nextOpening b G, J=nextOpening x H, K=nextOpening b J; c and f active at K; f actually selected K→nextOpening f K; c active there.
IsMove inputs: `hmDE` (V5:60), `hmEF` (:61), `hmFG` (:64), `hmGH` (:65), `hmHJ` (:66), `hmJK` (:67), `hmKL` (:69); plus unused `hmTB` (:57, finding F1).
Active-maximum facts: `hmKL : IsMove ds K (nextOpening f K)` is the actual maximum at K and drives `returned_second_excludes_first` (V5:106); the conclusion's L-continuation disjuncts carry `IsMove ds L (nextOpening q L)` with `M≤nextOpening q L` and the L/M/N alternatives, returned from the paid join `actual_prefix_f_selected_c_active_L_join` (ClaudeTailKFReturnDec4JoinV2.lean:92-133), which takes the same IsMove chain as explicit inputs.
Hypotheses: `hno : NoFirstClear ds` (conditional tail state), `hmin`, four memberships, `hwB`, all InWay activity facts (`hwcB, hwbC, hwfD, hwbE, hwcF, hwBG, hwxH, hwBJ, hcK, hfK, hwcL`), freshness `hfreshC : ¬InWay f C`, `hclearcE : ¬InWay c E`, opening identities as equalities.
Conclusion: 7f<3c ∧ 3x<b ∧ 15x<7f ∧ 1/8<H ∧ H<91/228 ∧ ∃ L M, L=nextOpening f K ∧ M=nextOpening c L ∧ 3f<c ∧ 1/8<L ∧ L<7/8 ∧ InWay c L ∧ ¬InWay f/x/1 L ∧ ¬InWay f M ∧ (outsider q ∨ b-continuation with LonelyAt-or-outsider ∨ c-move M continuation with LonelyAt-or-outsider) — identical text to the paid join's conclusion (JoinV2:114-133).
Supplied premises retained: all of the above except 19<b, 19/3<c, 3c<b, 1/8<E<1/3, x≠b,c,f,1 — those are discharged in-module (V5:95-144).
Complement: premise discharge for this named actual prefix only; not first-landing, not branch reachability, no physical per-runner assembly.

### 2. N8Review.TailFSelectedRecaptureAdapterDec4V3.actual_prefix_f_selected_c_recapture_discharge (V3:53-94)
Entry state: as (1) extended L → M → N → P with L=nextOpening f K, M=nextOpening c L, N=nextOpening b M, P=nextOpening y N, b active at M, y active at N, c active at P and actually selected P→nextOpening c P.
IsMove inputs: `hmDE, hmEF, hmFG, hmGH, hmHJ, hmJK, hmKL` (:62-71), `hmLM, hmMN, hmNP` (:76), `hmP` (:77); unused `hmTB` (:59, finding F1).
Active-maximum facts: `hmKL` drives `returned_second_excludes_first` via the V3 normalization line (:110-111); `hmP` and the L/M/N moves are fed to the accepted join `actual_prefix_c_recapture_join` (ClaudeTailFreshYRecaptureDec4JoinV3.lean:35-74), whose conclusion returns `IsMove ds P R` for the derived R and the terminal `IsMove ds R (nextOpening r R)` disjunction with `3*c≤r`.
Hypotheses: same raw prefix as (1) plus hymem, hwbM, hwyN, hwcP, identities hL/hM/hN/hP.
Conclusion: the derived guard tuple (19<b ∧ 19/3<c ∧ 3c<b ∧ 1/8<E ∧ E<1/3 ∧ x≠b,c,f,1) conjoined with the recapture join's full conclusion (V3:78-94), including 7f<3c, 3x<b, 15x<7f, R window, phase identities nc/mc, 3/4<c(P−M), 8y<3c, recapture strips, and the LonelyAt-R∧7/8≤R-or-outsider alternative.
Supplied premises retained: all raw activity/identity facts; discharged guards derived in-module (:99-149).
Complement: same as (1); additionally the L→M, M→N, N→P moves are supplied branch witnesses, not proved to occur.

### 3. N8Review.TailFSelectedFreshFAfterCAdapterDec4V3.actual_prefix_f_selected_fresh_f_consumer (Consumer V3:33-80)
Entry state: as (2) with R=nextOpening c P actually specialized, f clear at P, f active at R, f actually selected R→nextOpening f R.
IsMove inputs: `hmTB` (supplied, consumed only by passing to the adapter which ignores it — finding F1), `hmDE…hmKL, hmLM, hmMN, hmNP, hmP` (:38-57), `hmR : IsMove ds R (nextOpening f R)` (:58), normalized at :71-72 to `IsMove ds (nextOpening c P) (nextOpening f (nextOpening c P))`.
Active-maximum facts: the adapter call (:62-66) supplies the whole IsMove chain to theorem (2); the join call (:73-79) supplies it plus the normalized `hmRnorm` to `actual_word_fresh_f_after_c_join` (ClaudeTailFreshFAfterCDec4JoinV1.lean:32-75), whose conclusion carries `IsMove ds P R`, `IsMove ds R S` and the final selector disjunction with `3*f≤r`.
Hypotheses: no guard premises taken (claim verified: signature :34-58 contains no 19<b, 19/3<c, 3c<b, E-window, or x-distinctness inputs); guards are derived via the adapter (:62-68).
Conclusion: the guard tuple ∧ `FreshFAfterCOutcome ds b c f x y … (nextOpening c P)` (:59-61), whose abbrev (:15-31) is textually identical to JoinV1's conclusion (:60-75), including 45/7<c, 8y<3c, 46y<21f, f phase bands, 1/6<f(S−R)<1/4, clearances at S, and LonelyAt-S∧7/8≤S-or-outsider.
Supplied premises retained: the full raw word activity/identity facts plus hfP/hwfR/hmR.
Complement: composition only; not a first-landing or reachability theorem; no continuation beyond S; physical per-subject assembly untouched.

## Declarations and #print axioms

| file | declaration | kind | #print axioms |
|------|-------------|------|---------------|
| V5 | first_opening_bound (:19) | private theorem | present (:150); [propext, Classical.choice, Quot.sound] |
| V5 | first_b_return_ratio (:33) | private theorem | present (:151); standard |
| V5 | actual_prefix_f_selected_c_active_L_discharge_guards (:51) | public theorem | present (:152); standard |
| Adapter V3 | first_opening_bound (:22) | private theorem | present (:157); standard |
| Adapter V3 | first_b_return_ratio (:36) | private theorem | present (:158); standard |
| Adapter V3 | actual_prefix_f_selected_c_recapture_discharge (:53) | public theorem | present (:159); standard |
| Consumer V3 | FSelectedDerivedGuards (:11) | abbrev (Prop) | none (definition, not a theorem/lemma/helper) |
| Consumer V3 | FreshFAfterCOutcome (:15) | abbrev (Prop) | none (definition) |
| Consumer V3 | actual_prefix_f_selected_fresh_f_consumer (:33) | public theorem | present (:82); standard |

Check logs: V5 exit_code 0 with 3 standard-axiom prints; Adapter V3 exit_code 0 with 3; Consumer V3 exit_code 0 with 1. No sorry, admit, native_decide or axiom declaration in any subject (grep clean).

## Version deltas (verified by diff)

Adapter V2→V3: namespace rename plus exactly the one normalization line
`have hwcL' : InWay c (nextOpening f K) := by simpa only [hL] using hwcL` (V3:110)
feeding `returned_second_excludes_first` at :111; V2 and its failed log untouched on disk.
Consumer V2→V3: rebase onto Adapter V3 plus exactly
`exact ⟨⟨hb19,hc19,hcb,hElo,hEhi,hxb,hxc,hxf,hx1⟩,hfresh⟩` (V3:80) replacing `exact ⟨hguards,hfresh⟩` after the rcases decomposition of the abbrev tuple — type-correct because FSelectedDerivedGuards unfolds to that conjunction.

## Reviewed hashes (sha256)

- TailFSelectedPremiseDischargeDec4V5.lean: 71c65cccac0a876fc8dd2cc137179a1f10f70d7df80ce01986c97e97e54c0843 — matches the brief.
- TailFSelectedRecaptureAdapterDec4V3.lean: ac79167b5168563bec8dbe8129e12c720019d7224016f1851d6517130f5da148
- TailFSelectedFreshFAfterCAdapterDec4V3.lean: 8850a8eae089560e8623ba36fef050bdf7f5b9e73b6908302cd557079918cf79

Claims tested and confirmed: 3c<b from the first b return (V5:95, helper :33-44); 15x<7f from f-active-K history using only in-module-derived 3c<b and 7f<3c, not the retained guards (V5:102-104, CoreV2:204-254); f>15/7 (V5:105); 3f<c from returned-second (V5:106, TailThirdHandoverV2:46-51); c>45/7, b>135/7, 19<b, 19/3<c (V5:107-110); B<9/56 and the E window 1/8<E<2489/7560<1/3 (V5:96, 130-140); x≠b,c,f,1 (V5:139-149); no circular chooser use; adapter and consumer claims as stated. Verdict APPROVE-EXACT-SCOPE, with F1/F2 as minor scope-hygiene items only.
