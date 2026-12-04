# Tail returning-b continuation review

Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

## Frozen source and acceptance records

I reviewed the accepted helper chain and actual-prefix adapter:

| Module | Source SHA256 | Checked declarations |
|---|---|---:|
| `TailReturningBRollingDec3V4.lean` | `827ac2d9578d422ecc4b82bf12983606d8607b5f7c6d05e6c65275e8377d2293` | 4 |
| `TailReturningBRollingDec3EntryCoreV1.lean` | `5913170ea1ec8ba74988b589b3e6aeb9b7d42d10ee564f559cf6c2c0a587286c` | 3 |
| `TailReturningBRollingDec3EntryV5.lean` | `feea8198c3f74c20dd0977a44b8340bdb6598e7d371b196ebe892d407fa590c5` | 2 |

Each source hash matches its check record. All three checks exit 0, and all
nine printed footprints contain only `propext`, `Classical.choice`, and
`Quot.sound`. The accepted `TailFreshOutsiderRollingDec3EntryV4` is an
upstream dependency (SHA256
`1e46457be389a737366343bebf5e5af854019e0f59385dac2af99ec4dfb1d4b0`).
Only EntryV5 is credited for the actual-prefix adapter: EntryV3 was modified
after submission and EntryV4 did not pass its check.

## Actual prefix, ratio provenance, and selected branch

EntryV5 fixes the first event `B=nextOpening(b,1/8)` and includes `b` active
there plus the actual `IsMove` from `1/8` to B. It then supplies the actual
opening identities and `IsMove` steps through B→C→D→E→F→G→H→J, along with the
branch conditions `3*c<b`, `19<b`, `19/3<c`, `f` clear at its earlier C,
and `c` clear at E. From those event facts, accepted `actual_event_ratios`
derives `7*f<3*c` and `3*f<b`; it also preserves the required c/f phase facts.
The accepted outsider-entry result derives `3*x<b` and the actual maximum
selected at J. The result uses that same q witness and the implication
`q=b`; it does not assume globally that b wins at J.

When q=b, the event adapter sets `K=nextOpening(b,J)` and applies the accepted
K helper to the actual J→K move. At K it proves `1/8<K<7/8` and clearance of
b, x, and the anchor. For each of c and f, it gives the exact dichotomy:
either the reader is clear at K, or it was clear at J and its active-at-K
phase lies in the open-left, closed-right fresh-entry sliver. A reader active
at J is shown clear at K by the paid returned-second law and the derived
speed bound. `NoFirstClear` forces an actual maximum-selected move at K. If
both c and f are clear at K, that selected reader is distinct from
`1,b,x,c,f`; if either c or f is in the fresh-entry case, no outsider claim
is made.

## Limits

This result covers only the actual b-selected q branch at J and its next
opening K. The q≠b branch at J is not handled. The possible fresh c/f
readers at K remain explicit alternatives, and even when a new reader is
forced, its later interaction is not resolved. No whole-tail or universal
isolation conclusion follows. The premises are exact normalized finite
reading history and actual `IsMove` steps; no physical-lift or global
coverage claim is made here.
