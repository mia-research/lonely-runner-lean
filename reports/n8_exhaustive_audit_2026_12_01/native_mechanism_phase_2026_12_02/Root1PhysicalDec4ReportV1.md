# Root1 physical consumer adapter (RW3-ROOT1-PHYSICAL, ReportV1)

Rules: 1, 5, 7, 8, 13, 15, 16, 18, 22. Claude, 2026-12-04, Actual Remaining Work items 3 and 4. Report-only.

Grade: **DRAFT**. Nothing here is compiled; root is the sole compiler.

## 0. Reload and drift gate

Files read this turn:
- `OWNER_FRAMEWORK_ANCHOR_v1.txt`
- `docs/n8/RULES_n8_v5.md`
- `ACTUAL_REMAINING_WORK_v4.md`
- `ACTIVE_WORKFLOW.json`, lines 1–733 plus a grep for physical and anchor entries.

Remaining Work v4 item 4 retains ordinary positive distinct physical speeds and the per-subject conclusion. Item 3 keeps universal membership as a separate premise. Both constraints are kept here.

Reused APIs, with signatures read from `LonelyRunnerFresh/Fresh/Cascade.lean` and `Framework.lean`:

| API | Statement used |
|---|---|
| `isMove_self_iff` | `IsMove ds t t ↔ LonelyAt ds t`, for positive readings |
| `start_le_seq` | the start of a cascade sequence is at most every later term |
| `disparitySet_pos` | physical disparities are positive |
| `isolatedAt_iff_lonelyAt` | physical isolation at t is loneliness of the disparity set at t |
| `cascadeFixes_iff_isolation` | `Isolation v k ↔ CascadeFixes (disparitySet v k) (1/(8m))` |

The image algebra copies the accepted `H1PhysicalAdapterV2`. The normalized readings are `Parent2529CascadeV3.readings g = univ.image g`. No generic law is proved again.

## 1. Modules

**`Root1PhysicalTransportDec4V1.lean`** is the generic scoped transport, staged now.
- Its only import is `Root1EndpointSlowTransferV4`, so it has no anchor dependency.
- It has 5 theorems, each with `#print axioms`:

| theorem | content |
|---|---|
| `lonely_of_cascadeFixes` | from `CascadeFixes ds t₀` with positive readings: some `s ≥ t₀` with `LonelyAt ds s`. The fixed index gives a self-move, then `isMove_self_iff`, then `start_le_seq`. |
| `normalized_readings_pos` | the normalized readings are positive, from `himage` and `disparitySet_pos`. |
| `physical_lonely_of_normalized` | time rescaling `t = s/m`: `d·(s/m) = (d/m)·s` and `d/m ∈ readings g` by `himage`. |
| `physical_time_after_start` | `1/(8m) ≤ s/m` whenever `1/8 ≤ s`. |
| `physical_of_normalized_cascadeFixes` | assumes `hv`, `hm`, `himage`, and a LOCAL premise `CascadeFixes (readings g) (1/8)`. Concludes there is `s ≥ 1/8` with normalized `LonelyAt` at `s`, `1/(8m) ≤ s/m`, `IsolatedAt v k (s/m)`, `Isolation v k`, and physical `CascadeFixes (disparitySet v k) (1/(8m))`. |

The last step of `physical_of_normalized_cascadeFixes` uses the existing converter and carries a `[PROVISIONAL: counting tool]` comment there. No budget proof is added.

**`Root1PhysicalConsumerDec4V1.lean`** is the main consumer. It is held and not submitted.
- It imports the transport and `Root1NativeAnchorsDec4V5`. That import is a placeholder: V5 is the staged candidate, it is not accepted, and its check log is empty on disk.
- It has 1 theorem, `root1_physical_isolation_and_cascadeFixes`, with the same conclusion as the transport. Its hypotheses are `hv`, `hm`, `hp : Root1Domain g` and `himage`. It applies the transport to the anchor's `root1_closed_domain_cascade_fixes hp`.
- If root names a final anchor version other than V5, a new consumer version will change only the import line and that one qualified name.

## 2. Mathematical reasoning

1. Write the normalized cascade as `seq`, with `seq 0 = 1/8` and a fixed index N where `seq (N+1) = seq N`. Rewriting `hmv N` with that equation gives `IsMove (seq N) (seq N)`.
2. By `isMove_self_iff`, `seq N` is a lonely normalized instant.
3. Each move goes forward in time when the readings are positive (`le_of_isMove`), so `start_le_seq` gives `1/8 ≤ seq N`. The instant is therefore positive.
4. Positivity of the readings is not taken from `Root1Domain`. It follows from `himage`: each reading has the form `e/m`, with `e` a physical disparity, which is positive because the physical speeds are distinct (`hv`), and with `m > 0`.
5. Rescale time to `t = s/m`. For each physical disparity d, `d·t = (d/m)·s`, and `d/m` is a normalized reading. So every physical disparity is clear at t, which is `LonelyAt (disparitySet v k) t`.
6. That is `IsolatedAt v k t` with `t > 0`, which is the subject's own isolation.
7. Physical `CascadeFixes` from `1/(8m)` follows from the paid converter. `1/(8m)` is the rescaled normalized start `(1/8)/m`.

Normalized ties are allowed: the image is a Finset, and the transport never uses injectivity of `g`. Distinctness enters only through the physical `hv`.

## 3. Frame fit

- **Cascade as oracle (rules 1 and 8).** The isolation comes from the normalized cascade's own fixed point, which the native anchor phases supply. The adapter adds no instant of its own: the physical instant is the forced normalized instant rescaled by the subject's `d_min`. That rescaling is the owner's scale invariance.
- **Rule 5.** Every physical speed is positive, and there is no stationary-runner frame. Disparities are `|v i − v k|`, readings relative to the subject, which has positive speed.
- **Rule 7.** The only counting step is the existing `cascadeFixes_iff_isolation` converter, tagged at the step. There is no clock, budget, density or coverage. The adapter itself adds no covering claim; the anchor V5 header has its own `[PROVISIONAL: covering]` tag, which the consumer inherits.
- **Not imported.** No classical template, no stationary convention and no universal membership is used.

## 4. Unresolved complement (explicit)

- **Global membership.** Nothing here proves that every physical arrangement and subject has a `g` with `Root1Domain g` and the image identification `himage`. Arrangements whose normalized image lies outside `Root1Domain` are not covered. Neither is any route that produces `himage` from a raw arrangement (sorting, normalization by `d_min`, and the 7-reading form with `g0 = 1`). Items 3 and 4 remain OPEN for those.
- **Anchor.** The consumer is only as good as the final anchor. V5 is unaccepted and its check is empty, so the consumer stays held.
- **Image identification.** Every reading must have the form `d/m` exactly, which forces `g0 = 1` (the reading for `d = m`). The adapter requires `himage` and does not derive it.
- **Rule-22 exceptions.** None inside the adapter: it has no case splits.

## 5. Owed

- Root compile of `Root1PhysicalTransportDec4V1` now. Expected axioms ⊆ {propext, Classical.choice, Quot.sound}; this is unverified.
- Root names the final anchor version. Then the consumer is compiled, as V1 if the final version is V5, otherwise as a new version.
- Root maths and frame review.
