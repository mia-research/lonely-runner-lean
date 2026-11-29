# bandwin_2529_merge_v1.py -- union-merge pass over the D=1 certified-stratum
# pieces (bandwin_2529_pieces_v1.jsonl -> bandwin_2529_pieces_v2.jsonl).
# New file; edits nothing existing.
#
# Greedy single-coordinate union-merge to fixpoint (the split solver's merger):
# two pieces differing in one coordinate j with touching faces (K_j + W_j ==
# K'_j) and equal other coordinates merge iff the union box's own cert_box
# certifies (exact integers).  Union-merge preserves the covered union, so the
# coverage of the certified roots is preserved; the audit re-runs anyway.
# Final pass: domination filter (drop pieces inside another piece).
import json, sys, time
from math import gcd
from multiprocessing import Pool

N8 = '/Users/trentpalelei/Desktop/Math Ex/experiments/n8'
PIECES_IN = N8 + '/bandwin_2529_pieces_v1.jsonl'
PIECES_OUT = N8 + '/bandwin_2529_pieces_v2.jsonl'


def cert_box(K, W, D):
    cands = [(1, 1)]
    for i in range(1, 7):
        Ki = K[i]
        lo8 = -(-Ki // D)
        hi8 = (7 * Ki) // D
        a0 = lo8 + ((1 - lo8) % 8)
        for a in range(a0, hi8 + 1, 8):
            if a >= 1:
                cands.append((a * D, Ki))
    best = None
    for (a, b) in cands:
        if a < b or 7 * b < a:
            continue
        yn, yd = 7, 1
        laps = [0] * 7
        ok = True
        for m in range(1, 7):
            num = K[m] * a - b * D
            if num < 0:
                ok = False
                break
            jm = num // (8 * b * D)
            laps[m] = jm
            enum = (8 * jm + 7) * D
            him = K[m] + W[m]
            if enum * b < a * him:
                ok = False
                break
            if enum * yd < yn * him:
                yn, yd = enum, him
        if not ok or yn * b < a * yd:
            continue
        vol = 1
        for m in range(1, 7):
            wmax = ((8 * laps[m] + 7) * yd) // yn - K[m]
            if wmax < W[m]:
                wmax = W[m]
            vol *= wmax
        if best is None or vol > best[0]:
            best = (vol, a, b, yn, yd, laps)
    return best


def faces_ok(pc):
    K, W, D, J = pc['K'], pc['W'], pc['D'], pc['J']
    xn, xd = pc['X']
    yn, yd = pc['Y']
    if D <= 0 or xd <= 0 or yd <= 0:
        return False
    if xd > xn or 7 * xd < xn:
        return False
    if xn * yd > yn * xd:
        return False
    if 7 * yd < yn:
        return False
    if K[0] != D or W[0] != 0 or J[0] != 0:
        return False
    for i in range(7):
        if K[i] < 0 or W[i] < 0:
            return False
        if (8 * J[i] + 1) * xd * D > xn * K[i]:
            return False
        if yn * (K[i] + W[i]) > yd * D * (8 * J[i] + 7):
            return False
    return True


def union_key(l, j):
    return (l['D'], tuple((l['K'][m], l['W'][m]) for m in range(7) if m != j))


def merge_pass(pieces):
    pieces = [dict(p) for p in pieces]
    merged = 0
    for rounds in range(1, 8):
        progress = False
        for j in range(1, 7):
            buckets = {}
            for idx, l in enumerate(pieces):
                if l is None:
                    continue
                buckets.setdefault(union_key(l, j), []).append(idx)
            for idxs in buckets.values():
                if len(idxs) < 2:
                    continue
                idxs.sort(key=lambda i: pieces[i]['K'][j])
                for a in range(len(idxs) - 1):
                    ia, ib = idxs[a], idxs[a + 1]
                    la, lb = pieces[ia], pieces[ib]
                    if la is None or lb is None:
                        continue
                    if la['K'][j] + la['W'][j] != lb['K'][j]:
                        continue
                    Ku = list(la['K']); Wu = list(la['W'])
                    Wu[j] = la['W'][j] + lb['W'][j]
                    best = cert_box(Ku, Wu, la['D'])
                    if best is None:
                        continue
                    vol, a2, b2, yn2, yd2, laps = best
                    g1, g2 = gcd(a2, b2), gcd(yn2, yd2)
                    nu = {'D': la['D'], 'K': Ku, 'W': Wu, 'J': list(laps),
                          'X': [a2 // g1, b2 // g1], 'Y': [yn2 // g2, yd2 // g2],
                          'vol': vol}
                    assert faces_ok(nu), 'merged piece failed mirror'
                    pieces[ia] = nu
                    pieces[ib] = None
                    merged += 1
                    progress = True
        pieces = [p for p in pieces if p is not None]
        print('  round %d: %d pieces (%d merges so far)' % (rounds, len(pieces), merged))
        if not progress:
            break
    return pieces, merged


def main():
    t0 = time.time()
    pieces = [json.loads(l) for l in open(PIECES_IN)]
    print('input pieces: %d' % len(pieces))
    assert all(faces_ok(p) for p in pieces)
    pieces, merged = merge_pass(pieces)
    # domination filter
    pieces.sort(key=lambda p: -p['vol'])
    live = []
    for p in pieces:
        if not any(all(q['K'][m] <= p['K'][m] and p['K'][m] + p['W'][m]
                       <= q['K'][m] + q['W'][m] for m in range(7)) for q in live):
            live.append(p)
    print('after domination filter: %d live pieces' % len(live))
    # coverage audit against the certified root set
    certkeys = [tuple(k) for k in json.load(open(N8 + '/bandwin_2529_certkeys_v1.json'))]
    buckets = {}
    for pc in live:
        for v in range(pc['K'][6], pc['K'][6] + pc['W'][6]):
            buckets.setdefault(v, []).append(pc)
    miss = 0
    for k in certkeys:
        if not any(all(pc['K'][m + 1] <= k[m] < pc['K'][m + 1] + pc['W'][m + 1]
                       for m in range(6)) for pc in buckets.get(k[5], ())):
            miss += 1
    print('AUDIT: %d/%d certified roots uncovered' % (miss, len(certkeys)))
    assert miss == 0
    sigs = {(tuple(p['X']), tuple(p['Y']), tuple(p['J'])) for p in live}
    print('signatures: %d' % len(sigs))
    with open(PIECES_OUT, 'w') as f:
        for i, pc in enumerate(live):
            pc2 = {kk: pc[kk] for kk in ('D', 'K', 'W', 'J', 'X', 'Y', 'vol')}
            pc2['id'] = i
            f.write(json.dumps(pc2) + '\n')
    print('wrote %s' % PIECES_OUT)
    print('%.1f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
