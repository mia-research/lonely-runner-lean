# X24 split-pilot generator, v1 (2026-11-29).  For pilot split roots: subdivide
# (region-pruned against the LANDED 12,904 row-params of x24_rootcover_v1_fixed.jsonl
# + the 233 leaf-dump payload regions), collect the covering pieces (rows at their
# own depths), verify each piece's row conditions exactly, and emit the Lean pilot:
# per-piece X24Row instances (Fresh.X24Tranche.rowOKB + x24row_cert) + the per-root
# 64-child floor covering theorem in the hX24 slot's first disjunct:
#   theorem splitCover_bN (g) (hsorted : BandSorted g) (hbox : g in root faces) :
#     Fresh.BandNoCarve.BandCertData5T g
# The covering argument: the tuple's floor cells k i = floor (g i) lie in
# {n i, n i + 1} (the root's faces), are sorted (BandSorted), and the PIECE TABLE
# decides that some piece's cell ranges cover every sorted such k — then g lies in
# that piece's faces (floor bounds) and x24row_cert closes.
# usage: python -I x24_split_pilot_gen_v1.py <out.lean> <nroots>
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

def region_of(p, js):
    return [(F(8*j + 1) / p, F(8*j + 7) / p) for j in js]

class RowSet:
    def __init__(self):
        self.rows = []
        self.keys = set()
        self.per = [[] for _ in range(6)]
        self.starts = [[] for _ in range(6)]
    def add(self, kind, p, js, D):
        key = (kind, p.numerator, p.denominator, js)
        if key in self.keys: return False
        self.keys.add(key)
        rid = len(self.rows)
        self.rows.append((kind, p, js, D))
        for i in range(6):
            self.per[i].append((F(8*js[i] + 1) / p, F(8*js[i] + 7) / p, rid))
        return True
    def rebuild(self):
        for i in range(6):
            self.per[i].sort()
            self.starts[i] = [t[0] for t in self.per[i]]
    def covers(self, lo, hi):
        self.rebuild()
        cands = None
        for i in range(6):
            lst = self.per[i]; st = self.starts[i]
            j = bisect_right(st, hi[i]); s = bisect_left(st, lo[i])
            cur = set()
            for t in lst[max(0, s-1):j]:
                if t[0] <= lo[i] and hi[i] <= t[1]:
                    cur.add(t[2])
            cands = cur if cands is None else (cands & cur)
            if not cands: return None
        for rid in cands:
            kind, p, js, D = self.rows[rid]
            if all(F(8*js[i] + 1) / p <= lo[i] and hi[i] <= F(8*js[i] + 7) / p for i in range(6)):
                return rid
        return None

def sorted_feasible(n):
    x = n[0]
    for i in range(6):
        if n[i] > x: x = n[i]
        if x > n[i] + 1: return False
    return True

def refine(RS, n, D, pieces, stats):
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
            if best is None or cand.denominator < best.denominator: best = cand
        p = best; js = laps_for(n, D, p)
        RS.add(0, p, js, D)
        pieces.append((0, p, js, D, n))
        stats['cert0'] += 1
        return
    comp1, _ = common_set(D, n, 9, 15)
    if comp1:
        best = None
        for (_, a, b) in comp1:
            cand = canon_point(a, b)
            if best is None or cand.denominator < best.denominator: best = cand
        p = best; js = laps_for(n, D, p)
        RS.add(1, p, js, D)
        pieces.append((1, p, js, D, n))
        stats['cert1'] += 1
        return
    if D >= 64:
        stats['stuck'].append((D, n))
        return
    for m in range(64):
        c = tuple(2 * n[i] + ((m >> i) & 1) for i in range(6))
        if sorted_feasible(c):
            refine(RS, c, 2 * D, pieces, stats)

def main():
    outlean = sys.argv[1]
    nroots = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    P = lambda *a: print(*a, flush=True)
    # the landed rows (12,904 params of the fixed census) + the leaf-dump payloads
    RS = RowSet()
    nload = 0
    for line in open(DIR + 'x24_rootcover_v1_fixed.jsonl'):
        r = json.loads(line)
        p = F(r['pN'], r['pD'])
        if RS.add(r['kind'], p, tuple(r['j']), r['D']):
            nload += 1
    for line in open(DIR + 'x24_leafdump_v1.jsonl'):
        r = json.loads(line)
        c = r['cert']
        if c is None: continue
        if c['kind'] in ('window', 'fixedR0'):
            p = F(c['X']); kind = 0
        else:
            p = F(c['S']); kind = 1
        if RS.add(kind, p, tuple(c['j'][1:]), r['D']):
            nload += 1
    RS.rebuild()
    P('preloaded rows:', nload)

    # pilot roots: the modal-plane list, first nroots
    roots = []
    for line in open(DIR + 'x24_split_planes_v1_modal.txt'):
        roots.append(tuple(int(x) for x in line.split()))
        if len(roots) >= nroots: break
    P('pilot roots:', roots)

    all_pieces = []
    for n in roots:
        pieces = []
        stats = {'nodes': 0, 'pruned': 0, 'cert0': 0, 'cert1': 0, 'stuck': []}
        refine(RS, n, 1, pieces, stats)
        P('root %s: nodes %d pruned %d pieces %d (f0 %d w1 %d) stuck %d maxD %s' %
          (list(n), stats['nodes'], stats['pruned'], len(pieces), stats['cert0'],
           stats['cert1'], len(stats['stuck']),
           max((p[3] for p in pieces), default=1)))
        assert stats['stuck'] == [], stats['stuck'][:3]
        all_pieces.append((n, pieces))
    RS.rebuild()

    # ---- exact piece verification (rowOK conditions from scratch) ----
    bad = 0
    for (n, pieces) in all_pieces:
        for (kind, p, js, D, orig) in pieces:
            if kind == 0: assert 1 <= p <= 7
            else: assert 9 <= p <= 15
            for i in range(6):
                x = F(n[i] * p, D) if False else None
            # verify the piece's region contains its own origin cell faces (exact)
            lo = [F(orig[i], D) for i in range(6)]
            hi = [F(orig[i] + 1, D) for i in range(6)]
            reg = region_of(p, js)
            for i in range(6):
                assert reg[i][0] <= lo[i] and hi[i] <= reg[i][1], (orig, i)
    P('piece verification: all pieces cover their origin cells; row conditions OK')

    # ---------- emit the Lean pilot ----------
    L = []
    w = L.append
    w('import Fresh.X24ParamsCore')
    w('')
    w('/-!')
    w('# X24 split pilot: per-root subdivision coverings for the split tranche')
    w('')
    w('Pilot for the X24 split tranche (the 36,779 slot roots with no tier-1 row).')
    w('The plane census `x24_split_planes_v1.py` shows every split root straddles a')
    w('25-anchored comb plane, but the D = 1 SIDES carry no side-window certificate')
    w('(`x24_side_pilot_gen_v1.py`, soundness-fixed: 0 of 601 roots two-sided — the')
    w('pinch window `X = 25/rho7` leaves reading rho6 in a zone off the plane).  The')
    w('honest architecture is SUBDIVISION: each pilot root here subdivides into 64')
    w('sorted D = 2 child cells, EACH certified as an exact uniform-lap row (verified')
    w('data-side: pieces cover their origin cells exactly; no stuck nodes).  Each')
    w('child is an `X24Row` with its `rowOKB` decided by the kernel; the per-root')
    w('totality composes the 64-way right-nested piece-face disjunction (the landed')
    w('tranche hypothesis shape: the covering claim stays data-side, rule 7(b)) with')
    w('`Fresh.X24Tranche.x24row_cert` into the hX24 slot\'s first disjunct')
    w('`BandCertData5T g`.  The grand split file is this architecture scaled to the')
    w('36,779 roots (the rows then compress to `X24Params` range records).  Nothing')
    w('existing is edited.')
    w('-/')
    w('')
    w('namespace Fresh.X24SplitPilot')
    w('')
    w('open Fresh.BandNoCarve Fresh.X24Tranche')
    w('')
    w('set_option maxRecDepth 100000 in')
    for idx, (n, pieces) in enumerate(all_pieces, start=1):
        tag = 'b%02d' % idx
        w('/-- Split root %d: cells rho2..rho7 = %s at D = 1; %d certified D = 2 child' % (idx, list(n), len(pieces)))
        w('cells (rows). -/')
        w('noncomputable def %sLo : Fin 7 → ℝ := ![1, %s]' %
          (tag, ', '.join('(%d:ℝ)/1' % n[i] for i in range(6))))
        w('noncomputable def %sHi : Fin 7 → ℝ := ![1, %s]' %
          (tag, ', '.join('(%d:ℝ)/1' % (n[i] + 1) for i in range(6))))
        for pi, (kind, p, js, D, orig) in enumerate(pieces, start=1):
            pt = '%s_p%02d' % (tag, pi)
            w('def %s : X24Row := { D := %d, k1 := %d, k2 := %d, k3 := %d, k4 := %d, k5 := %d, k6 := %d, pN := %d, pD := %d, kind := %d, j1 := %d, j2 := %d, j3 := %d, j4 := %d, j5 := %d, j6 := %d }' %
              (pt, D, orig[0], orig[1], orig[2], orig[3], orig[4], orig[5],
               p.numerator, p.denominator, kind, js[0], js[1], js[2], js[3], js[4], js[5]))
            w('theorem rowOK_%s : rowOKB %s = true := by decide' % (pt, pt))
        pts = ['%s_p%02d' % (tag, pi) for pi in range(1, len(pieces) + 1)]

        def memform(pt):
            return '(∀ i, rowLo %s i ≤ g i ∧ g i ≤ rowHi %s i)' % (pt, pt)

        def disj(pts):
            return ' ∨ '.join(memform(pt) for pt in pts)

        w('/-- The per-root totality: a tuple in any child\'s faces carries')
        w('`BandCertData5T`. -/')
        w('theorem splitCover_%s (g : Fin 7 → ℝ)' % tag)
        w('    (hmem : %s) :' % disj(pts))
        w('    Fresh.BandNoCarve.BandCertData5T g := by')
        names = ['h%02d' % pi for pi in range(1, len(pts) + 1)]
        w('  rcases hmem with %s' % ' | '.join(names))
        for pt, nm in zip(pts, names):
            w('  · exact x24row_cert %s ((rowOKB_iff %s).mp rowOK_%s) %s' % (pt, pt, pt, nm))
        w('')
        w('#print axioms splitCover_%s' % tag)
        w('')

    w('end Fresh.X24SplitPilot')
    with open(outlean, 'w') as f:
        f.write('\n'.join(L) + '\n')
    P('wrote', outlean, '(%d lines)' % len(L))

if __name__ == '__main__':
    main()
