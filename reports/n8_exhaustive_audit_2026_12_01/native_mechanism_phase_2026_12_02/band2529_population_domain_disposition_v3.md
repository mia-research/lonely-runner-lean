# Band 25–29 stored-domain disposition, version 3

Rules: 1, 8, 13, 15, 18, 20, 22.

## Exact fixed-input result

[PROVISIONAL: covering] The bounded exact subtraction covered all 75,897 original resister parents, using the existing post-merge resister boxes and current main pieces. It partitioned 2,309,986 open grid cells with denominator-16 faces. The resister closed-box union covers the full weakly sorted parent domain for 6,761 roots. For 69,136 roots it leaves at least one strictly sorted open cell outside every saved resister box. Together, these roots have 1,380,920 retained symbolic residual cells. Another 82,277 uncovered open cells are unsorted-only; no root is classified as omitted solely because of an unsorted-only cell. The main family contributes no positive-volume overlap with these parents; all 19,534 main boxes have integer faces at denominator 1. Main boundary-only contacts are retained separately in the intersection index and cannot cover an open residual cell.

The residual file stores each region as `[parent_id, lo1,…,lo6, hi1,…,hi6]` in sixteenth-unit offsets from that original root. Each record denotes a product of open intervals, restricted by `1 < x1 < … < x6`. These are exact symbolic domains, not sampled vectors. Parent ordinals and root tuples are in the gzip status file; exact positive clipped source faces and source row IDs are in the positive intersection index.

## Relationship to the cascade mechanism

The original source has two independent geometry defects: selecting a coordinate with current width `W>1` resets it to a half-unit child and drops the remainder, and a multi-coordinate mask emits only all-low/all-high choices, omitting mixed interiors. The saved leaves have passed `union_merge` across the accumulated rows, so they do not retain the split-tree ancestry needed to assign each residual cell to one defect or the other.

Parent 0, `(2,2,3,5,7,25)`, has four stored-union residual cells but is fully discharged by the accepted `Parent2529CascadeCompositionV1` theorem over its whole continuous sorted parent. That geometric omission is not an isolation failure. The other 69,135 roots are not connected to that paid parent proof in this audit. Their exact geometric feature is the residual cell complement of the stored faces; the specific cascade forcing and whether it is the same or a different displacement mechanism are **NOT UNDERSTOOD**. No isolation failure or universal population gap is claimed. This is the next mechanism question; no new cascade population was run.

The omitted/covered status of all 75,897 fixed roots independently agrees with `band2529_sorted_domain_independent_verification_v2.json` (69,136 omitted / 6,761 covered), which reads the v4 subtraction summary. Every retained strictly sorted open cell is physically realizable as the positive, distinct speed family `b, b+1, b+x1,…,b+x6` for any `b>0`, with least-speed subject `b` and minimum disparity `d_min=1`. This symbolic realization does not evaluate or predict the cascade.

## Reproducibility and scope

The full pass completed in 18.5 seconds, below the 90-second limit, 3,000,000-cell cap and 300,000,000-byte raw-output cap. It checked exact integer JSON fields, sorted roots, pinned coordinate `K0=D,W0=0`, nonnegative widths, denominator divisibility by 16, and stable hashes before/after reading. Strict-order feasibility for each open cell used the necessary-and-sufficient prefix test `max(16,a1,…,ai)<bi`; strict order is dense off the finite grid cuts, and interpolation toward `yi=ki+i/7` proves density through weak-order ties and parent faces. The finite union of closed boxes then extends coverage from the open-cell interiors to the whole sorted parent wherever no feasible residual cell remains.

| Artifact | SHA-256 |
|---|---|
| Split source | `6b6c9aad82e269afe921a37862a38ef13e3b9627a2d2c5b37117be0874593160` |
| Original parents | `23cc06640db3726e1d96bfffe760596997cb196f986a7ac491eba72a973b9040` |
| Resister leaves | `45334049d25ccf70e56284c4484fa77e6faf7e36414a9d50836d8b92e36f1f0e` |
| Main pieces | `e95a455f9a0f69c5f496343935f4fd096c4fa95912092705471268d593399c52` |
| Intersection-index script | `ca66ea0c6c749e7fdaca2a30995c46835b4ef1d3195766bd83547e12204badb8` |
| Positive intersection rows | `4c276f4468bde9a71aed309099e3e4c7812aa733449eb7ea2466e86a0e3ad809` |
| Subtraction script v4 | `b41d1b22230ed553b0c2ef6e4697b1d3830239f4e702cb6981a3538ae7f8cace` |
| Per-parent status v4 | `b8859f68d5e9c839b3469935e893ba9b6f8135ec81b326b0b69daee95d47ce88` |
| Symbolic residual cells v4 | `6a50f9fa1251629cfd8d60fb9e5fa543a15925ff56bdd470aa7e7de2a356def5` |
| Independent whole-parent classification | `e802ac636a09c2d1301eac969c4f925ae5034cb8c6ce16de90268fc83623f619` |

Machine-readable counts, complete before/after input hashes, proof-interface argument, and per-parent artifact references are in `band2529_population_domain_subtraction_v4.json`. The run reads only fixed existing rows; it does not regenerate certificates, evaluate new speed vectors, or run the cascade on the residual domains.
