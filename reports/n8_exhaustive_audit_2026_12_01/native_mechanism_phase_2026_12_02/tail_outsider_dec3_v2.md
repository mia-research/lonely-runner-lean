# Outsider continuation, Dec. 3 (v2)

## Scope and result

This continues the accepted fresh-`f`-at-`C`, `c`-clear-at-`E` branch after actual `b,c,b,f,b,c,b` handovers. The prior accepted `TailFreshClearJoinDec3V4.normalized_fresh_clear_branch` reaches an outsider `x` at `H`, with `b,c,f,1` clear. This report covers the precise slice where `x` was also in the way at `G` and remains in the way at `H`.

The actual `G → H` move selects `b`. Applying the accepted pair-return law `N8Review.TailThirdHandover.returned_second_excludes_first` gives `3b < x` and proves `b` clear at `J = nextOpening(x,H)`. The accepted cascade face has `7f < 3c < b`, `c`'s own opening at `G`, `f`'s own opening at `E`, `c(H−G) < 1/12`, and `f(H−E) < 5/14`. These bounds and `x(J−H) < 1/4` yield

- `c(J−H) < 1/36`, so `c(J−G) < 1/9 < 3/4`;
- `f(J−H) < 1/84`, so `f(J−E) < 31/84 < 3/4`.

Thus `c` and `f` remain clear at `J` from their own-opening phases. Since `x ≥ 1` and `H < 91/228`, `J < 37/57 < 7/8`; also `J > 1/8`, so anchor `1` is clear at `J`. At `J`, all five readers `b,c,f,x,1` are clear. The saved `NoFirstClear` condition therefore forces an actual maximum-selected reader `y` at `J`, distinct from all five.

The wrapper `N8Review.TailOutsiderDec3EntryV6.actual_prefix_active_G_forces_second_outsider` derives the c-phase at `G`, c/f travel bounds, and endpoint bounds from actual `D→E→F→G→H→J` opening identities and active-reader facts. Its relevant existing-prefix inputs are `E∈(1/8,1/3)`, `b>19`, `c>19/3`, `3c<b`, and `7f<3c`; it does not take a core-clear hypothesis as input. In particular, it derives `f(H−E) < 5/28` from the three actual opening gaps.

## Verified artifacts

- `TailOutsiderDec3V4.lean`, theorem `N8Review.TailOutsiderDec3V4.active_at_G_forces_second_outsider`: isolated check exit 0, source SHA-256 `868dca048445370f601ea9c1f6e6d5d8c383865b10fd31a85331f04b97043ade`; every declared theorem/helper has only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
- `TailOutsiderDec3EntryV6.lean`, theorem `N8Review.TailOutsiderDec3EntryV6.actual_prefix_active_G_forces_second_outsider`: isolated check exit 0, source SHA-256 `0540cdc226788c6651a1f68d1509d4c38ae0cd8e5f7e1bb2af3a73e5578efe0f`; both `#print axioms` rows contain only those standard axioms. Its checked report dependency is helper V4 at the hash above.
- Pair-return mechanism source: accepted `TailThirdHandoverV2.lean`, `N8Review.TailThirdHandover.returned_second_excludes_first`.
- Upstream branch source: accepted `TailFreshClearEntryDec3V2`, `TailFreshClearAtESelectorDec3V4`, and `TailFreshClearJoinDec3V4` artifacts. The entry wrapper states the opening identities and active-reader facts required by the new application.

The compiler warnings in EntryV6 are unused provenance/event hypotheses and `ring` after `field_simp`; they do not change the checked theorem or its axiom list.

## Source-version note

An earlier helper file `TailOutsiderDec3V3.lean` was edited after its accepted check: four `≤` spellings were changed only by adding surrounding spaces. The previous recorded source hash was `3242aba033dabb8d7a2aae1a7c2e400bc7e5da30752faad4228e9068c20ef613`; the changed file hash was `4e7c775b6a7cea72c5bea3d59a6f8b591297adc779fb507111e65526e6c87fa8`. That historical check is not evidence for the changed bytes. V4 is the separately checked source used by EntryV6.

## Remaining unknown slice

An H-outsider `x` clear at `G` is still **NOT UNDERSTOOD**. This includes `x` active at `E` or `F` but clear at `G`, and `x` clear at sampled points `E,F,G` but active at `H`. The actual max relations give only weak comparisons: activity at `E` implies `nextOpening(x,E) ≤ F`; activity at `F` implies `nextOpening(x,F) ≤ G`; activity at `G` implies `nextOpening(x,G) ≤ H`. Ties are included. Only the last comparison plus activity at `H` satisfies the paid pair-return mechanism applied here. Earlier activity followed by clearance at `G` supplies no such return premise, and no paid rebound/recovery profile has yet been connected to this face.

Accordingly, this proves a genuine continuation for the active-at-`G` slice only. It is not a universal outsider continuation, a uniform move bound, or a cascade-closure result. The clear-at-`G` complement remains open.
