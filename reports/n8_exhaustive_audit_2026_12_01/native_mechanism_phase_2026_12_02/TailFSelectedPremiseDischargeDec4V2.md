# f-selected K / c-active L: retained-premise discharge

Rules: 1, 6, 8, 13, 15, 16, 18, 22.

## Result

On the named actual prefix, the retained guards `3*c<b`, `19<b`, `19/3<c`, and `1/8<E<1/3` follow from the incoming B/C/D/E opening and return data plus the actual f-return at K and c activity at L. The downstream checked raw-prefix join can therefore be applied without taking those four guards as inputs. This is branch-scoped evidence; it does not establish that every arrangement reaches this branch.

## Exact derivation

- From `b`'s own opening at `B=nextOpening b (1/8)` and `c`'s own opening at `C=nextOpening c B`, the exact own-opening return law gives `3/4 < b*(C-B)`. The c opening gives `c*(C-B)<1/4`. Therefore `3*c<b`.
- The actual event-ratio adapter then supplies `7*f<3*c` from the recorded `C<D<E<F` events, the active returns, and the explicit clear-at-C/E facts.
- The accepted f-active-K history lemma gives `15*x<7*f`; with the saved-domain lower bound `1≤x`, this implies `15/7<f`.
- Since `f` and `c` are both active at K, c active at `L=nextOpening f K`, and `K→L` is an actual move, the accepted returned-second law gives `3*f<c`. Thus `45/7<c` and, using `3*c<b`, `135/7<b`. In particular `19/3<c` and `19<b`.
- The exact initial opening bound gives `B<9/56`. The three successive own-opening gaps satisfy `C-B<7/180`, `D-C<7/540`, and `E-D<7/60`, using respectively `c>45/7`, `b>135/7`, and `f>15/7` with the strict quarter-turn gap. Hence

  `E < 9/56 + 7/180 + 7/540 + 7/60 = 2489/7560 < 1/3`.

  Chronology gives `1/8<E`.

The arithmetic uses only strict rational inequalities. It has no endpoint exception: each derived speed floor is strict, and each opening-gap inequality is strict.

## Reused results and scope

The proof adapter reuses `own_opening_phase` and `own_opening_return` from `ZCodeTailKOneActiveDec4CoreV2`, `actual_event_ratios` from `TailFreshAtEGapRatioDec3V3`, `actual_history_f_active_K_separates_x` and `returned_second_excludes_first`, then calls `ClaudeTailKFReturnDec4JoinV2.actual_prefix_f_selected_c_active_L_join` with the derived guards. It preserves that join's actual-step premises, weak maximum comparisons/ties, and complete endpoint disjunction.

Lean draft: `TailFSelectedPremiseDischargeDec4V3.lean`, SHA256 `0c0be2de1a654b1837fe6f62201aea84cb29116d08b041a6b29860bddf58b810`. It has not yet been root-compiled or independently accepted; this note records the exact mathematical argument and source-level intended reuse, not a Lean status claim.

## Distinctness guard discharge

The consumer no longer requires external `x≠b`, `x≠c`, `x≠f`, or `x≠1` premises. At H, b is at its own next opening; the accepted c-active-K and f-active-K history separators establish c and f clear there; after deriving the numeric floors and E window above, `actual_H_window` puts H strictly in `(1/8,7/8)`, so `one_clear_of_bounds` establishes anchor 1 clear. Since x is active at H, each equality with one of those clear readers contradicts `InWay x H`.

Updated Lean draft: `TailFSelectedPremiseDischargeDec4V4.lean`, SHA256 `88f8e8eacb64188a41e4358447fc68a46f5e2abb70714bbb01fb750b9e1eb4ca`. It remains pending root's serial compilation and independent review.
