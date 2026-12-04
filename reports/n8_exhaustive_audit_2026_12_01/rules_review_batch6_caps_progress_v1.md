# Rules review — 234-leaf exact inequality check

Rules: 13, 15, 18, 22. Read current rules, independent vertex checker/result and SideWindowCertV fields in SideWindowCert.lean:1160.

- Approved progress claim of whole-domain arithmetic reconciliation for all 234 stored leaves. The independent checker verifies 64 corners times two branches per leaf, 29,952 branch-vertex checks.
- hv1/3/4/5 are affine and nonnegative at all full-box corners, hence throughout each leaf. hv2 is exactly 7*h1 or -17*h1; the two sign domains cover each leaf including equality. Pinning, positivity and face bounds are separately checked.
- This is stronger than representative-point verification but remains an exact arithmetic transcription, not constructed Lean records, current theorem replay or completed tranche integration.
- Existing stored type identity and full forcing/same-mechanism explanation still belong to the forthcoming report; no earliest-cascade claim follows merely from accepting a window certificate.

Final caps report and batch synthesis remain pending review.
