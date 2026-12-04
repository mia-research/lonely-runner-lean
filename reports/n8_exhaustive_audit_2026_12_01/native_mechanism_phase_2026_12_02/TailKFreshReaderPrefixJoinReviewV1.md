# TailK actual-prefix join review

Rules: 1, 7, 8, 9, 13, 15, 16, 18, 20, 22.

## Checked evidence

`TailKFreshReaderRollingDec3JoinV6.lean` is bound to source SHA-256 `a0fde7c6078cdf5e399da2103b5c3151e613ef3c26ebd4eb05363afffcd1f4cf`; its check exits 0 and prints one theorem footprint, with only `propext`, `Classical.choice`, and `Quot.sound`. The record binds its checked local dependencies and reports the canonical manifest unchanged.

## Review and scope

The join preserves the actual B/C/D/E/F/G/H/J prefix and the accepted q=b continuation. It normalizes the fresh-at-C premise using both B and C equalities before deriving the actual event ratios. In the q=b branch, it obtains the same K and selected-reader r witnesses, derives the actual J→K `IsMove` from the producer witness and K equality, and applies the accepted full-history return separation only when both c and f are active at K. The weak maximum comparisons preserve ties; the c/f selected-reader alternatives are exactly the paid selector split.

The theorem leaves q≠b and the one-or-both-clear-at-K cases explicit. It does not force c/f returns, discharge the remaining selector complement, or claim a final isolation. This is a checked actual-prefix join for the named branch, not whole-tail or n=8 closure.
