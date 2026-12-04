# Root1 physical transport: independent review

Rules: 1, 5, 7, 8, 13, 16, 18, 22.

## Frozen sources and checks

- `Root1PhysicalTransportDec4V1.lean`: source SHA-256 `d2df38225fbbe760e415ea0277b5ce1fb56e2073103df00c3a2d2db412639933`; accepted check exit 0; all five printed theorem footprints use only `propext`, `Classical.choice`, and `Quot.sound`.
- `Root1PhysicalConsumerDec4V1.lean`: source SHA-256 `9978efc2aadeae3635bcf1affae4f3ec19a8bd47244e18e536ba3f8504f4f1e0`; accepted check exit 0; its public theorem footprint uses only the same standard three axioms.
- The consumer imports `Root1NativeAnchorsDec4V5`, the accepted whole closed normalized Root1-domain result. Its source retains a historical placeholder comment saying V5 is not yet accepted; the actual import and matching accepted check record govern the checked artifact. No source mutation was made.

## Mathematical and frame review

- The generic transport starts from a local normalized `CascadeFixes` premise. At its fixed index, the sequence has an actual self-move; `isMove_self_iff` gives a lonely normalized instant, and `start_le_seq` places it at or after (1/8). Positive physical disparities and the explicit image equality give positive normalized readings.
- The image equality sends each physical disparity (d) to a normalized reading (d/m). The identity (d(s/m)=(d/m)s) transfers normalized loneliness at (s) to physical loneliness at (s/m). Since (m>0), this time is positive and is at least (1/(8m)). Existing `isolatedAt_iff_lonelyAt` yields physical isolation; existing `cascadeFixes_iff_isolation` then yields physical `CascadeFixes` from (1/(8m)). The latter converter is correctly marked `[PROVISIONAL: counting tool]`.
- The consumer discharges the local normalized premise only from `Root1Domain` via `root1_closed_domain_cascade_fixes`. Physical assumptions remain explicit: `IsArrangement v`, subject `k`, `IsDmin v k m`, and exact equality of the normalized image with `image (d ↦ d/m) (disparitySet v k)`. No claim says every physical arrangement or subject has such a Root1 representative.
- Physical speeds remain positive and distinct; normalized disparities may repeat because the image is a `Finset`. The proof uses the explicit scale (t=s/m), with no stationary-runner convention.

The transport and consumer are mathematically sound at these scopes and reuse the paid cascade/isolation equivalences. They do not provide universal Root1 membership or a global n=8 theorem.
