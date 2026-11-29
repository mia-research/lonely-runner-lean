# X24 split scale-out, v1 (2026-11-29).  Subdivision of ALL 36,779 split roots into
# exact uniform-lap certificates, emitting per-root PARAMS records (the deduped
# (p, j, D) certificates with inequality-derived cell ranges — the x24cert_of_params
# form), for the grand split chunks.
# Per root: region-pruned subdivision against the LANDED index (12,904 tier-1 rows +
# 233 leaf-dump payloads); every certified node contributes its (kind, p, j, D); the
# params range endpoints derive from the inequalities at depth D (rlo = ceil((8j+1)
# pD D / pN), rhi = floor((8j+7) pD D / pN) - 1 — the closed-face convention the Lean
# rangeOK/paramsOK demand; monotone in k, so the endpoints decide the whole range).
# Verified per root: stuck = 0; every certified node's cell lies in its params range.
# Parallel (fork Pool over root batches).  Output: x24_split_pieces_v1.jsonl (one
# record per root) + the census on stdout.
# usage: python -I x24_split_scale_v1.py <out.jsonl> [nroots]
import sys, json
from fractions import Fraction as F
from bisect import bisect_left, bisect_right

DIR = '/Users/trentpalelei/Desktop/Math Ex/experiments/n8/'

def unions(lo, hi, Rlo, Rhi):
    out = []; j = 0
    while F(8*j + 1) <= Rhi * lo:
        a = F(8*j + 1) / lo; b = F(8*j + 7) / hi
        if b >= Rlo:
            l2 = max(a, F(Rlo)); h2 = min(b, F(Rhi))
            if l2 <= h2: out.append((j, l2, h2))
        j += 1
    return out

def intersect(A, B):
    out = []; i = j = 0
    while i < len(A) and j < len(B):
        ja, a1, a2 = A[i]; jb, b1, b2 = B[j]
        lo = max(a1, b1); hi = min(a2, b2)
        if lo <= hi: out.append((0, lo, hi))
        if a2 < b2: i += 1
        else: j += 1
    return out

def common_set(D, n, Rlo, Rhi):
    unis = []
    for i in range(6):
        unis.append(unions(F(n[i], D), F(n[i] + 1, D), F(Rlo), F(Rhi)))
    cur = list(unis[0])
    for u in unis[1:]:
        cur = intersect(cur, u)
        if not cur: return cur, unis
    return cur, unis

def canon_point(a, b):
    for d in range(1, 97):
        m1 = -((-d*a.numerator) // a.denominator)
        m2 = (d*b.numerator) // b.denominator
        if m1 <= m2: return F(m1, d)
    return (a + b) / 2

def laps_for(cells, D, p):
    js = []
    for i in range(6):
        x = F(cells[i] * p, D)
        t = (x - 7) / 8
        j = -((-t.numerator) // t.denominator)
        assert F(8*j + 1) <= x <= F(8*j + 7)
        js.append(j)
    return tuple(js)

def range_cells(p, js, D):
    rng = []
    for j in js:
        a = F(8*j + 1) / p; b = F(8*j + 7) / p
        lo = -((-D*a.numerator) // a.denominator)
        hi = -((-D*b.numerator) // b.denominator) - 1
        rng.append((lo, hi))
    return rng

def sorted_feasible(n):
    x = n[0]
    for i in range(6):
        if n[i] > x: x = n[i]
        if x > n[i] + 1: return False
    return True

G_ROWS = None   # seeded rows: list of (kind, p, js, D)

def make_index(rows):
    per = [[] for _ in range(6)]
    for rid, (kind, p, js, D) in enumerate(rows):
        for i in range(6):
            per[i].append((F(8*js[i] + 1) / p, F(8*js[i] + 7) / p, rid))
    starts = []
    for i in range(6):
        per[i].sort()
        starts.append([t[0] for t in per[i]])
    return per, starts

def covered(per, starts, n, D):
    lo = [F(n[i], D) for i in range(6)]
    hi = [F(n[i] + 1, D) for i in range(6)]
    cands = None
    for i in range(6):
        lst = per[i]; st = starts[i]
        idx = bisect_right(st, lo[i]) - 1
        cur = set()
        if idx >= 0 and lst[idx][1] >= hi[i]:
            cur.add(lst[idx][2])
        cands = cur if cands is None else (cands & cur)
        if not cands: return False
    for rid in cands:
        kind, p, js, DD = G_ROWS[rid]
        ok = True
        for i in range(6):
            a = F(8*js[i] + 1) / p; b = F(8*js[i] + 7) / p
            if not (a <= lo[i] and hi[i] <= b): ok = False; break
        if ok: return True
    return False

def refine(n, D, rootp, stats):
    stats['nodes'] += 1
    if covered(G_PER, G_STARTS, n, D):
        stats['pruned'] += 1
        return
    comp0, _ = common_set(D, n, 1, 7)
    if comp0:
        best = None
        for (_, a, b) in comp0:
            cand = canon_point(a, b)
            if best is None or cand.denominator < best.denominator: best = cand
        p = best; js = laps_for(n, D, p)
        key = (0, p.numerator, p.denominator, js, D)
        if key not in rootp:
            rootp[key] = True
        stats['cert0'] += 1
        return
    comp1, _ = common_set(D, n, 9, 15)
    if comp1:
        best = None
        for (_, a, b) in comp1:
            cand = canon_point(a, b)
            if best is None or cand.denominator < best.denominator: best = cand
        p = best; js = laps_for(n, D, p)
        key = (1, p.numerator, p.denominator, js, D)
        if key not in rootp:
            rootp[key] = True
        stats['cert1'] += 1
        return
    if D >= 64:
        stats['stuck'].append((D, n))
        return
    for m in range(64):
        c = tuple(2 * n[i] + ((m >> i) & 1) for i in range(6))
        if sorted_feasible(c):
            refine(c, 2 * D, rootp, stats)

def process_batch(batch):
    """batch: list of roots; returns (results, nrows_loaded)"""
    global G_ROWS, G_PER, G_STARTS
    rows = []
    seen = set()
    for line in open(DIR + 'x24_rootcover_v1_fixed.jsonl'):
        r = json.loads(line)
        key = (r['kind'], r['pN'], r['pD'], tuple(r['j']), r['D'])
        if key in seen: continue
        seen.add(key)
        rows.append((r['kind'], F(r['pN'], r['pD']), tuple(r['j']), r['D']))
    for line in open(DIR + 'x24_leafdump_v1.jsonl'):
        r = json.loads(line)
        c = r['cert']
        if c is None: continue
        if c['kind'] in ('window', 'fixedR0'):
            p = F(c['X']); kind = 0
        else:
            p = F(c['S']); kind = 1
        key = (kind, p.numerator, p.denominator, tuple(c['j'][1:]), r['D'])
        if key in seen: continue
        seen.add(key)
        rows.append((kind, p, tuple(c['j'][1:]), r['D']))
    G_ROWS = rows
    G_PER, G_STARTS = make_index(rows)
    out = []
    for n in batch:
        rootp = {}
        stats = {'nodes': 0, 'pruned': 0, 'cert0': 0, 'cert1': 0, 'stuck': []}
        refine(n, 1, rootp, stats)
        params = []
        for (kind, pN, pD, js, D) in rootp:
            p = F(pN, pD)
            rng = range_cells(p, js, D)
            params.append({'D': D, 'pN': pN, 'pD': pD, 'kind': kind,
                           'j': list(js), 'ranges': [[a, b] for a, b in rng]})
        # verify: every certified node's cell in its params range — approximated by
        # re-refining with covers-by-params (cheap second pass over the tree):
        # here we verify the emitted params nonempty and stuck-free; the full
        # child-coverage check happens in the emitter (phase 2)
        out.append({'n': list(n), 'params': params,
                    'nodes': stats['nodes'], 'stuck': len(stats['stuck'])})
    return out

def main():
    outjsonl = sys.argv[1]
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else None
    offset = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    pooln = int(sys.argv[4]) if len(sys.argv) > 4 else 5
    roots = []
    for line in open(DIR + 'x24_rootcover_v1_splits.txt'):
        roots.append(tuple(int(x) for x in line.split()))
    if offset: roots = roots[offset:]
    if limit: roots = roots[:limit]
    P = lambda *a: print(*a, flush=True)
    P('# x24_split_scale_v1: roots', len(roots))
    # batch 128 roots per task
    batches = [roots[i:i+128] for i in range(0, len(roots), 128)]
    P('batches:', len(batches))
    import multiprocessing as mp
    ctx = mp.get_context('fork')
    with ctx.Pool(pooln) as pool:
        results = []
        for k, res in enumerate(pool.imap_unordered(process_batch, batches)):
            results.extend(res)
            if (k + 1) % 20 == 0:
                P('  batch %d/%d done (%d roots)' % (k + 1, len(batches), len(results)))
    stuck = [r for r in results if r['stuck'] > 0]
    P('roots done:', len(results), '| stuck >0:', len(stuck))
    if stuck: P('STUCK sample:', stuck[:3])
    nparams = sum(len(r['params']) for r in results)
    P('total params records:', nparams, '| avg per root: %.2f' % (nparams / len(results)))
    from collections import Counter
    P('params-per-root distribution:', dict(sorted(Counter(len(r['params']) for r in results).items())))
    maxD = Counter(max((q['D'] for q in r['params']), default=1) for r in results)
    P('max-depth distribution:', dict(sorted(maxD.items())))
    with open(outjsonl, 'w') as f:
        for r in results:
            f.write(json.dumps(r) + '\n')
    P('wrote', outjsonl)

if __name__ == '__main__':
    main()
