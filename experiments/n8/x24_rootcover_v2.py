# X24 root covering, v1 (2026-11-29, revised after the smoke calibration).  The hX24
# slot of Fresh/BandComp.lean is
#   forall gs, BandRange gs -> BandSorted gs -> 23 <= gs 6 < 25 ->
#     BandCertData5T gs \/ BandSideWindowV gs
# (conclusion-level).  Under the E832 floor-cell convention the slot's range is exactly
# the D = 1 root boxes with n7 in {23,24}: 179,010 roots.  This instrument computes a
# ROW COVERING of the whole slot by exact uniform-lap certificates:
#   row = (kind, p = pN/pD, per-reading lap vector j, depth D) with validity region
#   per reading i:  gs i in [(8 j_i + 1)/p, (8 j_i + 7)/p]
#   (a depth-free box in reading space; every arrangement inside carries the
#   certificate: kind 0 -> BandFixedR0 (R0 = p in [1,7]), kind 1 -> BandW1 (S = p in
#   [9,15]); the pinned rho1 = 1 face is carried by the kind: j0 = 0 resp. 1).
# Pass 1 (per root, parallel): exact common set over [1,7]; nonempty -> kind-0 row.
#   (W1 at D = 1 is IMPOSSIBLE for every root: the face width 1 maps to a product
#   interval of width s >= 9 > 6 = the gap width -- verified in the smoke; the W1
#   branch is kept for form.)  The certificate point p is chosen canonically for
#   dedup: the smallest-denominator rational inside the common set (den scan 1..96).
#   Rows are keyed by (kind, p, j-vector); the D = 1 cell ranges derive per row.
# Pass 2 (split roots): roots whose D = 1 box is inside NO row region -- empirically
#   exactly the rho6-cell-6 columns (the pinch: rho6 face [6,7] fits gap 0 only at
#   R0 = 1, rho7 faces [23,24]/[24,25] fit gap 3 only from 25/23 resp. 25/24 up, and
#   (1, 25/23) resp. (1, 25/24) separate them) -- are subdivided with region-pruned
#   recursion against ALL accumulated rows (including the 228 leaf-dump payload
#   regions of x24_leafdump_v1.jsonl): a box inside any region is done; else exact W0,
#   else exact W1, else halve (sorted-feasible children).  At D = 64 every cell is
#   certified: a both-exact-empty D = 64 box would have been a DFS leaf and the leaf
#   dump certifies all of them -- so 'stuck' must stay 0 (the completeness check).
# Output: x24_rootcover_v1.jsonl (rows + per-split-root depth census) + stdout census.
# usage: python -I x24_rootcover_v1.py <out.jsonl>
import sys, json, glob, pickle
from fractions import Fraction as F
from bisect import bisect_left, bisect_right

DIR = '/Users/trentpalelei/Desktop/Math Ex/experiments/n8/'

# ---------- interval machinery (same uniform-lap family as x24_leafdump_v1.py) ----------

def unions(lo, hi, Rlo, Rhi):
    out = []
    j = 0
    while F(8*j + 1) <= Rhi * lo:
        a = F(8*j + 1) / lo
        b = F(8*j + 7) / hi
        if b >= Rlo:
            lo2 = a if a > Rlo else Rlo
            hi2 = b if b < Rhi else Rhi
            if lo2 <= hi2:
                out.append((j, lo2, hi2))
        j += 1
    return out

def intersect(A, B):
    out = []; i = j = 0
    while i < len(A) and j < len(B):
        ja, a1, a2 = A[i]; jb, b1, b2 = B[j]
        lo = a1 if a1 > b1 else b1
        hi = a2 if a2 < b2 else b2
        if lo <= hi: out.append((0, lo, hi))
        if a2 < b2: i += 1
        else: j += 1
    return out

def common_set(D, n, Rlo, Rhi):
    unis = []
    for i in range(6):
        lo = F(n[i], D); hi = F(n[i] + 1, D)
        unis.append(unions(lo, hi, F(Rlo), F(Rhi)))
    cur = list(unis[0])
    for u in unis[1:]:
        cur = intersect(cur, u)
        if not cur: return cur, unis
    return cur, unis

def canon_point(a, b):
    """smallest-denominator rational in the closed component [a, b] (den scan 1..96)"""
    for d in range(1, 97):
        m1 = -((-d*a.numerator) // a.denominator)          # ceil(d*a)
        m2 = (d*b.numerator) // b.denominator              # floor(d*b)
        if m1 <= m2:
            return F(m1, d)
    return (a + b) / 2

def laps_for(cells, D, p):
    """per-reading laps j with cells_i*p/D in [8j+1, 8j+7]; j = ceil((x-7)/8), verified"""
    js = []
    for i in range(6):
        x = F(cells[i] * p, D)
        t = (x - 7) / 8
        j = -((-t.numerator) // t.denominator)
        assert F(8*j + 1) <= x <= F(8*j + 7), (cells, D, str(p), i, str(x), j)
        js.append(j)
    return tuple(js)

def region_of(p, js):
    return [(F(8*j + 1) / p, F(8*j + 7) / p) for j in js]

# ---------- the row set with a per-reading interval index for fast containment ----------

class RowSet:
    """rows (kind, p, js, D, origin); region containment via per-reading sorted
    interval lists (bisect) + candidate intersection"""
    def __init__(self):
        self.rows = []          # (kind, p, js, D, origin)
        self.keys = set()       # (kind, pN, pD, js) dedup
        self.index = []         # per reading: sorted list of (lo, hi, rowid)

    def add(self, kind, p, js, D, origin):
        key = (kind, p.numerator, p.denominator, js)
        if key in self.keys: return False
        self.keys.add(key)
        rid = len(self.rows)
        self.rows.append((kind, p, js, D, origin))
        for i in range(6):
            a = F(8*js[i] + 1) / p
            b = F(8*js[i] + 7) / p
            self.index.append(None)  # placeholder, rebuilt lazily
        self._dirty = True
        return True

    def _rebuild(self):
        self.per = [[] for _ in range(6)]
        self.starts = [[] for _ in range(6)]
        for rid, (kind, p, js, D, origin) in enumerate(self.rows):
            for i in range(6):
                a = F(8*js[i] + 1) / p
                b = F(8*js[i] + 7) / p
                self.per[i].append((a, b, rid))
        for i in range(6):
            self.per[i].sort()
            self.starts[i] = [t[0] for t in self.per[i]]
        self._dirty = False

    def covers(self, lo, hi):
        """is the box (lo list, hi list) inside SOME row's region?"""
        if self._dirty: self._rebuild()
        # candidate rows per reading 0, then verify against all readings
        cands = None
        for i in range(6):
            lst = self.per[i]; st = self.starts[i]
            j = bisect_right(st, hi[i])       # regions with start <= hi[i]
            s = bisect_left(st, lo[i])        # first start >= lo[i]
            cur = set()
            for t in lst[max(0, s-1):j]:
                if t[0] <= lo[i] and hi[i] <= t[1]:
                    cur.add(t[2])
            cands = cur if cands is None else (cands & cur)
            if not cands: return None
        for rid in cands:
            kind, p, js, D, origin = self.rows[rid]
            ok = True
            for i in range(6):
                a = F(8*js[i] + 1) / p
                b = F(8*js[i] + 7) / p
                if not (a <= lo[i] and hi[i] <= b): ok = False; break
            if ok: return rid
        return None

def row_region_cells(p, js, D):
    """the D-level cell range product: k_i in [ceil(D(8j+1)/p), floor(D(8j+7)/p) - 1]
    (the closed-face convention Lean's cellOK demands: pN*(k+1) <= (8j+7)*pD*D at the
    top cell too; v1's ceil-1 passed cells whose top face sits past the gap edge)"""
    rng = []
    for j in js:
        a = F(8*j + 1) / p
        b = F(8*j + 7) / p
        lo = -((-D*a.numerator) // a.denominator)
        hi = (D*b.numerator) // b.denominator - 1
        rng.append((lo, hi))
    return rng

# ---------- pass 1 (parallel) ----------

G_LEAFROWS = None

def process_root(n):
    comp0, _ = common_set(1, n, 1, 7)
    if comp0:
        best = None
        for (_, a, b) in comp0:
            cand = canon_point(a, b)
            if best is None or cand.denominator < best.denominator:
                best = cand
        p = best
        js = laps_for(n, 1, p)
        return ('root', 0, p, js, n)
    return ('split', n)

# ---------- pass 2 (split roots, region-pruned) ----------

def refine_split(RS, n, D, stats, out):
    stats['nodes'] += 1
    lo = [F(n[i], D) for i in range(6)]
    hi = [F(n[i] + 1, D) for i in range(6)]
    if RS.covers(lo, hi) is not None:
        stats['pruned'] += 1
        return
    comp0, _ = common_set(D, n, 1, 7)
    if comp0:
        best = None
        for (_, a, b) in comp0:
            cand = canon_point(a, b)
            if best is None or cand.denominator < best.denominator:
                best = cand
        p = best; js = laps_for(n, D, p)
        if RS.add(0, p, js, D, ('split', n, D)):
            out.append((0, p, js, D, n))
        stats['cert0'] += 1
        stats['maxD'] = max(stats['maxD'], D)
        return
    comp1, _ = common_set(D, n, 9, 15)
    if comp1:
        best = None
        for (_, a, b) in comp1:
            cand = canon_point(a, b)
            if best is None or cand.denominator < best.denominator:
                best = cand
        p = best; js = laps_for(n, D, p)
        if RS.add(1, p, js, D, ('split', n, D)):
            out.append((1, p, js, D, n))
        stats['cert1'] += 1
        stats['maxD'] = max(stats['maxD'], D)
        return
    if D >= 64:
        stats['stuck'].append((D, n))
        return
    for m in range(64):
        c = tuple(2 * n[i] + ((m >> i) & 1) for i in range(6))
        x = c[0]
        ok = True
        for i in range(6):
            if c[i] > x: x = c[i]
            if x > c[i] + 1: ok = False; break
        if not ok: continue
        refine_split(RS, c, 2 * D, stats, out)

# ---------- main ----------

def main():
    outjsonl = sys.argv[1]
    tier1_only = len(sys.argv) > 2 and sys.argv[2] == 'tier1'
    roots = []
    for n5 in (23, 24):
        def rec(idx, cur, acc):
            if idx < 0:
                roots.append(tuple(acc)); return
            for v in range(1, cur + 1):
                acc[idx] = v
                rec(idx - 1, v, acc)
        acc = [0]*6
        acc[5] = n5
        rec(4, n5, acc)
    P = lambda *a: print(*a, flush=True)
    P('# x24_rootcover_v1: slot roots (n7 in {23,24}):', len(roots))
    assert len(roots) == 179010

    RS = RowSet()
    # preload the leaf-dump payload regions (228 distinct payloads at D = 64)
    nleaf = 0
    seen = set()
    for line in open(DIR + 'x24_leafdump_v1.jsonl'):
        r = json.loads(line)
        c = r['cert']
        if c is None: continue
        if c['kind'] in ('window', 'fixedR0'):
            p = F(c['X']); kind = 0
        else:
            p = F(c['S']); kind = 1
        js = tuple(c['j'][1:])
        key = (kind, p.numerator, p.denominator, js)
        if key in seen: continue
        seen.add(key)
        RS.add(kind, p, js, 64, ('leaf', tuple(r['n'])))
        nleaf += 1
    P('leaf-dump payload rows preloaded:', nleaf)

    import multiprocessing as mp
    ctx = mp.get_context('fork')
    with ctx.Pool(6) as pool:
        res = pool.map(process_root, roots, chunksize=128)
    n_w0 = sum(1 for r in res if r[0] == 'root' and r[1] == 0)
    splits = [r[1] for r in res if r[0] == 'split']
    P('whole-root fixedR0 certs:', n_w0, '| split roots:', len(splits))
    from collections import Counter
    P('split roots by rho6-cell:', dict(Counter(n[4] for n in splits)))
    P('split roots by rho7-cell:', dict(Counter(n[5] for n in splits)))

    for r in res:
        if r[0] != 'root': continue
        _, kind, p, js, n = r
        RS.add(kind, p, js, 1, ('root', n))
    P('distinct rows after root pass:', len(RS.rows))

    if tier1_only:
        # bank the tier-1 rows and the split census; the split refinement is the
        # measured residue (36,779 roots; see the report)
        with open(outjsonl, 'w') as f:
            for rid, (kind, p, js, D, origin) in enumerate(RS.rows):
                rng = row_region_cells(p, js, D)
                f.write(json.dumps({'rid': rid, 'kind': kind, 'pN': p.numerator,
                                    'pD': p.denominator, 'j': list(js), 'D': D,
                                    'origin': origin[0],
                                    'ranges': [[a, b] for a, b in rng]}) + '\n')
        P('TIER1 ONLY: rows', len(RS.rows), '-> wrote', outjsonl)
        with open(DIR + 'x24_rootcover_v1_splits.txt', 'w') as f:
            for n in splits:
                f.write(' '.join(map(str, n)) + '\n')
        P('split roots banked:', len(splits), '-> x24_rootcover_v1_splits.txt')
        return

    stats = {'nodes': 0, 'pruned': 0, 'cert0': 0, 'cert1': 0, 'stuck': [], 'maxD': 1}
    out = []
    import time; t0 = time.time()
    for n in splits:
        refine_split(RS, n, 1, stats, out)
    P('split refinement: nodes', stats['nodes'], '| region-pruned', stats['pruned'],
      '| new fixedR0', stats['cert0'], '| new w1', stats['cert1'],
      '| stuck', len(stats['stuck']), '| new rows', len(out),
      '| max depth', stats['maxD'], '| %.1fs' % (time.time() - t0))
    if stats['stuck']:
        P('STUCK boxes (must be 0):', stats['stuck'][:5])

    # coverage verification:
    #  (a) every non-split root's D=1 faces inside some row region;
    #  (b) stuck == 0 (every split root's subdivision tree fully covered).
    unc = 0
    for r in res:
        if r[0] != 'root': continue
        n = r[4]
        lo = [F(n[i]) for i in range(6)]
        hi = [F(n[i] + 1) for i in range(6)]
        if RS.covers(lo, hi) is None: unc += 1
    P('coverage: non-split roots not inside any region:', unc, '(must be 0)',
      '| split trees complete:', stats['stuck'] == [])

    # emit rows
    with open(outjsonl, 'w') as f:
        for rid, (kind, p, js, D, origin) in enumerate(RS.rows):
            rng = row_region_cells(p, js, D)
            f.write(json.dumps({'rid': rid, 'kind': kind, 'pN': p.numerator,
                                'pD': p.denominator, 'j': list(js), 'D': D,
                                'origin': origin[0],
                                'ranges': [[a, b] for a, b in rng]}) + '\n')
    P('rows total:', len(RS.rows), '-> wrote', outjsonl)
    P('rows by (kind, D, origin):', dict(Counter((k, D, o[0]) for (k, _, _, D, o) in RS.rows)))

if __name__ == '__main__':
    main()
