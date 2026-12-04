# Band 25–29 generator omission conditions, version 1

Rules: 1, 8, 13, 15, 18, 20, 22.

## Source-derived conditions

At a recursive node `(K,W,D)`, `bandwin_2529_split_v1.py` doubles `K`, `W`, and `D`. For a selected coordinate `m`, a lower child has closed interval `[K[m]/D,(2K[m]+1)/(2D)]`; an upper child has `[(2K[m]+1)/(2D),(K[m]+1)/D]`. Their union is `[K[m]/D,(K[m]+1)/D]`. The original interval is `[K[m]/D,(K[m]+W[m])/D]`. Thus selecting `m` omits the slab `((K[m]+1)/D,(K[m]+W[m])/D]` exactly when `W[m]>1`; the omitted slab excludes the shared covered face. An unselected coordinate retains its entire interval because its width is doubled with the denominator.

Inductively, for an unmerged recursion path at depth `d` (`D=2^d`), each coordinate starts at `W=1`; every unselected level doubles its width and every selected level resets it to `1`. If its most recent selected child level was `s` (or `s=0` if never selected), then `W=2^(d-s)`. Therefore a selected coordinate is untruncated at a node only if it was also selected in the immediately preceding split, so its current `W=1`.

The multi-coordinate mask loop (`split_v1.py`, lines 142–170) emits only two children. For `k` selected coordinates, it chooses lower for all selected coordinates or upper for all selected coordinates; it does not emit the `2^k-2` mixed choices. The mixed interiors are omitted even when all selected widths equal one. Shared boundary faces remain in the emitted closed child boxes. These are independent defects: width-reset truncation applies to single-coordinate and multi-coordinate branches whenever a selected width exceeds one; diagonal-only omission applies for masks of size at least two.

The solver's final saved leaves have passed `union_merge`, which can combine adjacent certified boxes across coordinates and across the accumulated root list. Their final `W` fields therefore do not encode the recursive parent path. The source recurrence is exact, but original split masks and node ancestry cannot be inferred from final leaf widths alone.

## Existing-input size and intersection-index boundary

The fixed inputs contain 75,897 original integer unit parents, 141,111 saved resister leaves, and 19,534 current main pieces. A geometry-only candidate-cell estimate touches 217,669 integer root cells for resister leaves (maximum 24 per leaf) and 2,538,531 for main pieces (maximum 6,480 per piece). An exact trie intersection index took about 17.9 seconds: 217,669 positive-volume resister-leaf/root pairs, 8,833,202 boundary-only pairs, zero positive-volume main-piece/root pairs, and 4,434,032 boundary-only main-piece/root pairs. Boundary-only contacts are kept separate; they are not positive-volume coverage.

This is a source-box intersection index only. It does not establish that any parent is covered by the union of its intersecting boxes, and no summed-volume inference is valid. The saved split leaves are merged outputs, not recovered recursion lineage. Exact region subtraction and mechanism classification remain for root/reviewer direction.

## Read boundary

SHA-256 values were identical before and after the read-only size/index checks:

| Input | SHA-256 |
|---|---|
| `experiments/n8/bandwin_2529_split_v1.py` | `6b6c9aad82e269afe921a37862a38ef13e3b9627a2d2c5b37117be0874593160` |
| `experiments/n8/bandwin_2529_resisters_v1.json` | `23cc06640db3726e1d96bfffe760596997cb196f986a7ac491eba72a973b9040` |
| `experiments/n8/bandwin_2529_split_leaves_v1.json` | `45334049d25ccf70e56284c4484fa77e6faf7e36414a9d50836d8b92e36f1f0e` |
| `experiments/n8/bandwin_2529_pieces_v2.jsonl` | `e95a455f9a0f69c5f496343935f4fd096c4fa95912092705471268d593399c52` |

No generator, Lean proof source, SQL database, or audit ledger was changed. No new rows, samples, witnesses, or cascade runs were generated.
