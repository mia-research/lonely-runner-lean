# bandwin_2529_certify_v1.py -- the schema-2 (window-type) certifier for the
# [25,29) band's R0<1 roots (E918's 471,529-row stratum of the exact re-dump
# bandrep_r0_redump_25_29_v1.jsonl).  New file; edits nothing existing.
#
# Certificate form: the constant form Fresh.Certs.WindowCert consumes (the
# E986 [17,23) lesson, complete search): per piece, per-reading laps j with
#   exit   (8 j_i + 1) <= lo_i * X      (lo_i = K_i/D)
#   entry  hi_i * Y <= (8 j_i + 7)      (hi_i = (K_i + W_i)/D)
#   1 <= X <= Y <= 7,  reading 0 (rho_1) pinned to [1,1] with lap 0.
# For fixed X the laps are forced (largest j with exit at lo; entry bound grows
# with j), so the search over candidates X = (8j+1)/lo_i (all i, j with
# X in [1,7]) plus X = 1 is COMPLETE: any cert (X0, Y0) yields one at
# X* = max_i exit-threshold <= X0 with laps >= those at X0, hence Y* >= Y0.
# All arithmetic exact integers (raw fractions + cross-multiplication).
#
# Per-root the cert of MAXIMAL RECTANGLE VOLUME is kept: with laps and Y fixed,
# extending coordinate m to box face [K_m, floor((8j_m+7)/Y)] keeps every face
# condition (exit uses lo = K_m, unchanged; entry at the extended face by the
# floor).  The rect cover of the target roots is a sweep-order tiling: process
# roots in sweep order, skip covered roots, emit the uncovered root's own rect,
# flag dominated kept rects dead.  Every emitted piece is re-verified
# integer-exact on the PIECE box (the 7 WindowCert face forms), and the final
# audit re-checks every certified root lies in some live piece.
#
# Modes: control (the 83,641 landed schema-1 rows must certify 100%),
# target (the 471,529 R0<1 rows; cert + rect + tiling + coverage audit),
# side (the complement roots' certifiability census -- sample),
# split (dyadic single-coordinate splits for resisters; separate script run),
# all (control+target+side).
import json, sys, time
from math import gcd
from itertools import combinations_with_replacement
from multiprocessing import Pool

BASE = 1 << 20
N8 = '/Users/trentpalelei/Desktop/Math Ex/experiments/n8'
JSONL = N8 + '/bandrep_r0_redump_25_29_v1.jsonl'
PIECES_OUT = N8 + '/bandwin_2529_pieces_v1.jsonl'
CENSUS_OUT = N8 + '/bandwin_2529_certify_v1.out'


def cert_box(K, W, D):
    """Complete constant-form window search on the box faces lo_i = K_i/D,
    hi_i = (K_i + W_i)/D for readings i = 1..6 (reading 0 = rho_1 pinned to
    [1,1], lap 0).  K, W: length-7 lists with K[0] = D, W[0] = 0.
    Returns (best, fails): best = (vol, Xa, Xb, Yn, Yd, laps) for the
    max-volume certifying rect (X = Xa/Xb, Y = Yn/Yd unreduced; vol = the
    rect's cell count), or None; fails[m] = candidates whose first failing
    reading is m (split-coordinate heuristic)."""
    cands = [(1, 1)]
    for i in range(1, 7):
        Ki = K[i]
        lo8 = -(-Ki // D)          # ceil(Ki/D): smallest 8j+1 with X >= 1
        hi8 = (7 * Ki) // D        # floor(7*Ki/D): largest 8j+1 with X <= 7
        a0 = lo8 + ((1 - lo8) % 8)  # smallest a >= lo8 with a = 1 mod 8
        for a in range(a0, hi8 + 1, 8):
            if a >= 1:
                cands.append((a * D, Ki))
    fails = [0] * 7
    best = None
    for (a, b) in cands:
        if a < b or 7 * b < a:
            continue
        yn, yd = 7, 1              # pinned reading's entry bound: Y <= 7
        laps = [0] * 7
        ok = True
        for m in range(1, 7):
            num = K[m] * a - b * D
            if num < 0:
                fails[m] += 1
                ok = False
                break
            jm = num // (8 * b * D)
            laps[m] = jm
            enum = (8 * jm + 7) * D
            him = K[m] + W[m]
            if enum * b < a * him:      # entry bound e_m < X
                fails[m] += 1
                ok = False
                break
            if enum * yd < yn * him:    # new min entry bound
                yn, yd = enum, him
        if not ok:
            continue
        if yn * b < a * yd:             # X <= Y* failed
            fails[0] += 1
            continue
        vol = 1
        for m in range(1, 7):
            wmax = ((8 * laps[m] + 7) * yd) // yn - K[m]
            if wmax < W[m]:
                wmax = W[m]             # cannot happen; guard
            vol *= wmax
        if best is None or vol > best[0]:
            best = (vol, a, b, yn, yd, laps)
    return best, fails


def faces_ok(K, W, D, Xa, Xb, Yn, Yd, laps):
    """Integer-exact re-verification of the 7 WindowCert face forms on the box
    (the Lean bandWindow_of_int hypotheses' mirror)."""
    if D <= 0 or Xb <= 0 or Yd <= 0:
        return False
    if Xb > Xa or 7 * Xb < Xa:            # 1 <= X <= 7
        return False
    if Xa * Yd > Yn * Xb:                 # X <= Y
        return False
    if 7 * Yd < Yn:                       # Y <= 7
        return False
    for i in range(7):
        if K[i] < 0 or W[i] < 0:
            return False
        if (8 * laps[i] + 1) * Xb * D > Xa * K[i]:        # hexit
            return False
        if Yn * (K[i] + W[i]) > Yd * D * (8 * laps[i] + 7):  # hentry
            return False
    return True


def load_rows():
    ctrl, targ = [], []
    seen = set()
    for line in open(JSONL):
        r = json.loads(line)
        k = tuple(r['k'])
        assert k not in seen, 'duplicate root %s' % (k,)
        seen.add(k)
        (ctrl if r['r'] >= BASE else targ).append((k, r['r'], tuple(r['j'])))
    return ctrl, targ, seen


def work_cert(k):
    K = [1] + list(k)
    W = [0, 1, 1, 1, 1, 1, 1]
    best, fails = cert_box(K, W, 1)
    if best is None:
        return (k, None, tuple(fails))
    vol, a, b, yn, yd, laps = best
    assert faces_ok(K, W, 1, a, b, yn, yd, laps), 'cert failed mirror: %s' % (k,)
    return (k, (vol, a, b, yn, yd, tuple(laps)), None)


def run_pool(keys, procs=8):
    with Pool(procs) as p:
        return p.map(work_cert, keys, chunksize=512)


def inside(piece, k):
    K, W = piece['K'], piece['W']
    return all(K[m + 1] <= k[m] < K[m + 1] + W[m + 1] for m in range(6))


def tiling_cover(order_keys, certs):
    """Sweep-order tiling.  certs: key -> (vol, a, b, yn, yd, laps).
    Returns live pieces (list of dicts)."""
    pieces = []
    buckets = {}   # cell value k6 -> list of piece dicts (live or dead)
    for k in order_keys:
        rect = certs[k]
        k6 = k[5]
        hit = False
        for pc in buckets.get(k6, ()):
            if not pc['dead'] and inside(pc, k):
                hit = True
                break
        if hit:
            continue
        vol, a, b, yn, yd, laps = rect
        K = [1] + list(k)
        W = [0] + [((8 * laps[m] + 7) * yd) // yn - K[m] for m in range(1, 7)]
        assert faces_ok(K, W, 1, a, b, yn, yd, list(laps))
        g1, g2 = gcd(a, b), gcd(yn, yd)
        piece = {'D': 1, 'K': K, 'W': W, 'J': list(laps),
                 'X': [a // g1, b // g1], 'Y': [yn // g2, yd // g2],
                 'vol': vol, 'dead': False}
        # domination: flag kept pieces fully inside the new rect dead
        for pc in pieces:
            if not pc['dead'] and all(
                    piece['K'][m] <= pc['K'][m]
                    and pc['K'][m] + pc['W'][m] <= piece['K'][m] + piece['W'][m]
                    for m in range(7)):
                pc['dead'] = True
        pieces.append(piece)
        for v in range(k6, k6 + W[6]):
            buckets.setdefault(v, []).append(piece)
    return [pc for pc in pieces if not pc['dead']]


def main():
    t0 = time.time()
    mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
    out = []
    ctrl, targ, seen = load_rows()
    out.append('rows: %d control (r>=BASE), %d target (r<BASE), %d distinct roots'
               % (len(ctrl), len(targ), len(seen)))
    maxr = max(r for _, r, _ in ctrl)
    minr = min(r for _, r, _ in targ)
    out.append('control max r = %d (<= 7*BASE: %s); target max r = %d (< BASE: %s)'
               % (maxr, maxr <= 7 * BASE, minr, minr < BASE))

    # ---- CONTROL: the landed schema-1 rows must certify 100% ----
    ckeys = [k for k, _, _ in ctrl]
    cres = run_pool(ckeys)
    cfail = [k for k, c, _ in cres if c is None]
    out.append('CONTROL: %d/%d certified (%d failed) -- expect 100%%'
               % (len(cres) - len(cfail), len(cres), len(cfail)))
    if cfail:
        out.append('CONTROL FAILURES (first 10): %s' % (cfail[:10],))

    # ---- TARGET: the R0<1 roots ----
    tkeys = [k for k, _, _ in targ]
    if mode in ('all', 'target'):
        tres = run_pool(tkeys)
        tcert = {}
        resisters = []
        for k, c, f in tres:
            if c is None:
                resisters.append((k, f))
            else:
                tcert[k] = c
        out.append('TARGET: %d/%d certified at D=1 directly; %d resist'
                   % (len(tcert), len(tres), len(resisters)))
        for k, f in resisters[:10]:
            out.append('  resister %s failcounts %s' % (k, f))
        if resisters:
            json.dump([list(k) for k, _ in resisters],
                      open(N8 + '/bandwin_2529_resisters_v1.json', 'w'))
        pieces = tiling_cover([k for k in tkeys if k in tcert], tcert)
        out.append('TILING: %d live pieces cover the %d certified roots '
                   '(compression %.2fx over per-root pieces)'
                   % (len(pieces), len(tcert),
                      len(tcert) / max(1, len(pieces))))
        # final audit
        buckets = {}
        for pc in pieces:
            for v in range(pc['K'][6], pc['K'][6] + pc['W'][6]):
                buckets.setdefault(v, []).append(pc)
        miss = [k for k in tcert
                if not any(not pc['dead'] and inside(pc, k)
                           for pc in buckets.get(k[5], ()))]
        out.append('AUDIT: %d certified roots NOT covered by the live piece set'
                   % len(miss))
        sigs = {(tuple(pc['X']), tuple(pc['Y']), tuple(pc['J'])) for pc in pieces}
        maxW = [max(pc['W'][m] for pc in pieces) for m in range(1, 7)]
        out.append('SHAPES: %d distinct (X, Y, laps) signatures; max W per coord %s'
                   % (len(sigs), maxW))
        with open(PIECES_OUT, 'w') as f:
            for i, pc in enumerate(pieces):
                pc2 = {kk: pc[kk] for kk in ('D', 'K', 'W', 'J', 'X', 'Y', 'vol')}
                pc2['id'] = i
                f.write(json.dumps(pc2) + '\n')
        out.append('pieces written: %s' % PIECES_OUT)
        json.dump(sorted(tcert), open(N8 + '/bandwin_2529_certkeys_v1.json', 'w'))

    # ---- SIDE census: complement roots (not exact-certified by r0) ----
    if mode in ('all', 'side'):
        comp = []
        for k6 in (25, 26, 27, 28):
            for t in combinations_with_replacement(range(1, k6 + 1), 5):
                k = t + (k6,)
                if k not in seen:
                    comp.append(k)
        out.append('SIDE: %d complement roots total' % len(comp))
        sample = comp[:20000]
        cres2 = run_pool(sample)
        cs = sum(1 for _, c, _ in cres2 if c is not None)
        out.append('SIDE: sample of %d: %d certifiable (%.1f%%)'
                   % (len(sample), cs, 100.0 * cs / max(1, len(sample))))

    out.append('%.1f s' % (time.time() - t0))
    with open(CENSUS_OUT, 'w') as f:
        f.write('\n'.join(out) + '\n')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
