# Band 25–29 existing-box intersection index, version 1

Rules: 1, 8, 13, 15, 18, 20, 22.

`band2529_population_intersection_index_v1.py` performs an exact closed-box join of the fixed original parent rows to saved resister leaves and current main pieces. It emits positive-volume intersections with exact clipped closed faces in `band2529_population_positive_intersections_v1.jsonl.gz`; each coordinate face is an integer numerator over the source denominator. The companion JSON preserves original parent ordinals and tuples, per-parent relation counts, input SHA-256 values before and after the read, and the output hash.

The exact join found 217,669 positive-volume resister-leaf/parent intersections. Every one of the 75,897 parents has at least one such hit; the maximum is 16 hits for one parent. It found no positive-volume main-piece/parent intersections. All 19,534 main rows have denominator 1 and integer closed faces, so they align with the integer unit-parent grid; the exact lookup confirms only boundary contacts with these resister roots. Boundary-only relation totals are retained separately by parent in the summary: 8,833,202 resister-leaf contacts and 4,434,032 main-piece contacts. These contacts are not positive-volume coverage.

This is an intersection index, not recovered split recursion lineage: saved resister leaves are post-`union_merge` and can have changed extents. Relation counts and overlaps do not show that a parent is covered by a union. No region subtraction, new witness, source generator replay, cascade evaluation, or population claim was performed. Root/reviewer review is required before coverage subtraction.
