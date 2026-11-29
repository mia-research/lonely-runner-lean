# X24 split-root plane census, v1 (2026-11-29).  The 36,779 split roots of the tier-1
# census (x24_rootcover_v1_splits.txt: D=1 roots with no uniform-lap certificate) are
# straddlers of comb planes — the h3/E846 pattern in the (rho_j, rho7) pairs.  This
# instrument censuses the candidate planes with the universal rho7 anchor:
#   plane P(c, j):  25 * rho_j = c * rho7   (25 = 8*3+1, the rho7 lap-3 entry edge)
# with pinch point X = 25/rho7 = c/rho_j (clear for rho7 and rho_j exactly on the
# plane: both products sit on closed-gap entry edges [8k+1, 8k+7]).
# Straddle test on root (n, D=1):  25*n_j <= c*(n7+1)  and  25*(n_j+1) >= c*n7
# (the plane value c*rho7 - 25*rho_j takes both signs on the cell rectangle).
# For each root the c-window is [25*n_j/(n7+1), 25*(n_j+1)/n7] — ~1 wide, so the
# enumeration is O(#roots * #readings * ~2).
# Output: the census table (j, c) -> straddle count, ranked; plus per-root multiplicity.
# usage: python -I x24_split_planes_v1.py
import sys
from collections import Counter
from fractions import Fraction as F

DIR = '/Users/trentpalelei/Desktop/Math Ex/experiments/n8/'

def main():
    splits = []
    for line in open(DIR + 'x24_rootcover_v1_splits.txt'):
        v = [int(x) for x in line.split()]
        splits.append(tuple(v))
    P = lambda *a: print(*a, flush=True)
    P('# x24_split_planes_v1: split roots', len(splits))
    assert len(splits) == 36779

    census = Counter()            # (j, c) -> count
    multi = Counter()             # root -> number of straddled (j, c) planes
    per_root = {}
    for n in splits:
        n7 = n[5]
        hits = []
        for j in range(5):        # rho2..rho6 at indices 0..4
            nj = n[j]
            lo = F(25 * nj, n7 + 1)
            hi = F(25 * (nj + 1), n7)
            # integer c in [lo, hi]
            c0 = -((-lo.numerator) // lo.denominator)
            c1 = (hi.numerator) // hi.denominator
            for c in range(c0, c1 + 1):
                # straddle check: 25*nj <= c*(n7+1) and 25*(nj+1) >= c*n7
                if 25 * nj <= c * (n7 + 1) and 25 * (nj + 1) >= c * n7:
                    # exact-degenerate skip: plane through the corner only (both
                    # inequalities equalities) carries no open side
                    if 25 * nj == c * (n7 + 1) and 25 * (nj + 1) == c * n7:
                        continue
                    hits.append((j, c))
                    census[(j, c)] += 1
        for h in hits:
            multi[h] += 0  # placeholder
        per_root[n] = hits
        for _ in set(hits):
            pass
    P('distinct (j, c) planes straddled:', len(census))
    P('top 30 planes by straddle count (j = reading index 0..4 = rho2..rho6):')
    for (j, c), cnt in census.most_common(30):
        P('  rho%d (idx %d), c = %d (= 8*%d + %d): straddles %d roots' %
          (j + 2, j, c, (c - 1) // 8, (c - 1) % 8, cnt))
    # multiplicity distribution
    mcount = Counter()
    for n, hits in per_root.items():
        mcount[len(set(hits))] += 1
    P('per-root distinct-plane multiplicity:', dict(sorted(mcount.items())))
    # coverage: roots with at least one straddled plane
    cov = sum(1 for n, hits in per_root.items() if hits)
    P('roots with >=1 straddled (25-anchor) plane:', cov, '/', len(splits))

    # the modal plane's root list -> bank for the pilot
    (bj, bc), bcnt = census.most_common(1)[0]
    P('modal plane: 25*rho%d = %d*rho7, straddles %d roots' % (bj + 2, bc, bcnt))
    with open(DIR + 'x24_split_planes_v1_modal.txt', 'w') as f:
        for n, hits in per_root.items():
            if (bj, bc) in hits:
                f.write(' '.join(map(str, n)) + '\n')
    P('modal-plane root list -> x24_split_planes_v1_modal.txt')

    # full census table banked
    with open(DIR + 'x24_split_planes_v1_census.txt', 'w') as f:
        for (j, c), cnt in census.most_common():
            f.write('%d %d %d\n' % (j, c, cnt))

if __name__ == '__main__':
    main()
