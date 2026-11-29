# bandwin_2529_split_v1.py -- dyadic multi-coordinate split solver for the
# [25,29) schema-2 resisters (the D=1 boxes with no constant-form window cert).
# New file; edits nothing existing.
#
# A resister box (K, W, 1) is split at depth 2D in the FAILING coordinates
# (cert_box's failcounts: the readings whose exit/entry killed candidates).
# Solver order: single-coordinate splits first (with rollback on failure), then
# all nonempty masks over the failing coordinates, most-popcount first (mask 0
# -- no split -- is skipped: it is the parent box re-tried at double depth).
# Leaves are exact-certified pieces; a union-merge pass then merges same-depth
# leaves differing in one coordinate (siblings and family-mates) when the
# union's own cert_box certifies -- iterated to fixpoint.
#
# usage: [sample N | all]  ->  bandwin_2529_split_leaves_v1.json + census
import json, sys, time
from math import gcd
from multiprocessing import Pool

N8 = '/Users/trentpalelei/Desktop/Math Ex/experiments/n8'

MAXDEPTH_EXP = 4      # D <= 16
NODE_BUDGET = 3000    # cert_box calls per resister
PIECE_BUDGET = 96     # leaves per resister


def faces_ok(K, W, D, Xa, Xb, Yn, Yd, laps):
    if D <= 0 or Xb <= 0 or Yd <= 0:
        return False
    if Xb > Xa or 7 * Xb < Xa:
        return False
    if Xa * Yd > Yn * Xb:
        return False
    if 7 * Yd < Yn:
        return False
    for i in range(7):
        if K[i] < 0 or W[i] < 0:
            return False
        if (8 * laps[i] + 1) * Xb * D > Xa * K[i]:
            return False
        if Yn * (K[i] + W[i]) > Yd * D * (8 * laps[i] + 7):
            return False
    return True


def cert_box(K, W, D):
    """Mirror of bandwin_2529_certify_v1.cert_box; returns (best, fails)."""
    cands = [(1, 1)]
    for i in range(1, 7):
        Ki = K[i]
        lo8 = -(-Ki // D)
        hi8 = (7 * Ki) // D
        a0 = lo8 + ((1 - lo8) % 8)
        for a in range(a0, hi8 + 1, 8):
            if a >= 1:
                cands.append((a * D, Ki))
    fails = [0] * 7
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
                fails[m] += 1
                ok = False
                break
            jm = num // (8 * b * D)
            laps[m] = jm
            enum = (8 * jm + 7) * D
            him = K[m] + W[m]
            if enum * b < a * him:
                fails[m] += 1
                ok = False
                break
            if enum * yd < yn * him:
                yn, yd = enum, him
        if not ok:
            continue
        if yn * b < a * yd:
            fails[0] += 1
            continue
        vol = 1
        for m in range(1, 7):
            wmax = ((8 * laps[m] + 7) * yd) // yn - K[m]
            if wmax < W[m]:
                wmax = W[m]
            vol *= wmax
        if best is None or vol > best[0]:
            best = (vol, a, b, yn, yd, laps)
    return best, fails


def solve(K, W, D, state):
    """DFS; appends certified leaves to state['leaves']; True iff the whole box
    got covered."""
    state['nodes'] += 1
    if state['nodes'] > NODE_BUDGET or len(state['leaves']) >= PIECE_BUDGET:
        return False
    best, fails = cert_box(K, W, D)
    if best is not None:
        vol, a, b, yn, yd, laps = best
        assert faces_ok(K, W, D, a, b, yn, yd, laps)
        g1, g2 = gcd(a, b), gcd(yn, yd)
        state['leaves'].append({'D': D, 'K': K, 'W': W, 'J': list(laps),
                                'X': [a // g1, b // g1], 'Y': [yn // g2, yd // g2],
                                'vol': vol})
        return True
    exp = D.bit_length() - 1
    if exp >= MAXDEPTH_EXP:
        return False
    D2 = 2 * D
    K2b = [2 * x for x in K]
    W2b = [2 * x for x in W]
    # failing coordinates, most-failing first
    cand = [m for m in range(1, 7) if fails[m] > 0]
    cand.sort(key=lambda m: -fails[m])
    # single-coordinate splits first (rollback on failure)
    for m in cand:
        saved = len(state['leaves'])
        nsave = state['nodes']
        ok = True
        Kl = list(K2b); Wl = list(W2b); Wl[m] = 1
        if solve(Kl, Wl, D2, state):
            Ku = list(K2b); Wu = list(W2b); Ku[m] += 1; Wu[m] = 1
            if solve(Ku, Wu, D2, state):
                return True
            ok = False
        else:
            ok = False
        if not ok:
            del state['leaves'][saved:]
            state['nodes'] = nsave
        if state['nodes'] > NODE_BUDGET or len(state['leaves']) >= PIECE_BUDGET:
            return False
    # multi-coordinate masks over the failing coordinates, most-popcount first
    n = len(cand)
    masks = [m for m in range(1, 1 << n)]
    masks.sort(key=lambda x: (-bin(x).count('1'), x))
    for msk in masks:
        split = [cand[i] for i in range(n) if msk >> i & 1]
        saved = len(state['leaves'])
        nsave = state['nodes']
        ok = True
        for half in (0, 1):
            Kc = list(K2b); Wc = list(W2b)
            for m in split:
                if half:
                    Kc[m] += 1
                Wc[m] = 1
            if not solve(Kc, Wc, D2, state):
                ok = False
                break
        if ok:
            return True
        del state['leaves'][saved:]
        state['nodes'] = nsave
        if state['nodes'] > NODE_BUDGET or len(state['leaves']) >= PIECE_BUDGET:
            return False
    return False


def union_key(l, j):
    """Key of leaf l ignoring coordinate j (for the single-coordinate merge)."""
    t = tuple((l['K'][m], l['W'][m]) for m in range(7) if m != j)
    return (l['D'], j, t)


def union_merge(leaves):
    """Greedy single-coordinate union-merge to fixpoint."""
    leaves = [dict(l) for l in leaves]
    merged = 0
    rounds = 0
    while True:
        rounds += 1
        progress = False
        for j in range(1, 7):
            buckets = {}
            for idx, l in enumerate(leaves):
                if l is None:
                    continue
                buckets.setdefault(union_key(l, j), []).append(idx)
            for idxs in buckets.values():
                if len(idxs) < 2:
                    continue
                idxs.sort(key=lambda i: leaves[i]['K'][j])
                for a in range(len(idxs) - 1):
                    ia, ib = idxs[a], idxs[a + 1]
                    la, lb = leaves[ia], leaves[ib]
                    if la is None or lb is None:
                        continue
                    if la['K'][j] + la['W'][j] != lb['K'][j]:
                        continue
                    Ku = list(la['K']); Wu = list(la['W'])
                    Wu[j] = la['W'][j] + lb['W'][j]
                    best, _ = cert_box(Ku, Wu, la['D'])
                    if best is None:
                        continue
                    vol, a, b, yn, yd, laps = best
                    assert faces_ok(Ku, Wu, la['D'], a, b, yn, yd, laps)
                    g1, g2 = gcd(a, b), gcd(yn, yd)
                    leaves[ia] = {'D': la['D'], 'K': Ku, 'W': Wu, 'J': list(laps),
                                  'X': [a // g1, b // g1], 'Y': [yn // g2, yd // g2],
                                  'vol': vol}
                    leaves[ib] = None
                    merged += 1
                    progress = True
        leaves = [l for l in leaves if l is not None]
        if not progress or rounds > 6:
            break
    return leaves, merged, rounds


def work(k):
    K = [1] + list(k)
    W = [0, 1, 1, 1, 1, 1, 1]
    state = {'leaves': [], 'nodes': 0}
    ok = solve(K, W, 1, state)
    return (k, ok, state['leaves'], state['nodes'])


def main():
    t0 = time.time()
    res = json.load(open(N8 + '/bandwin_2529_resisters_v1.json'))
    arg = sys.argv[1] if len(sys.argv) > 1 else '2000'
    keys = [tuple(k) for k in res]
    if arg != 'all':
        keys = keys[:int(arg)]
    print('resisters: %d, solving %d' % (len(res), len(keys)))
    with Pool(8) as p:
        out = p.map(work, keys, chunksize=8)
    nfail = [k for k, ok, _, _ in out if not ok]
    leaves = []
    for k, ok, lv, nd in out:
        leaves.extend(lv)
    nodes = sum(nd for *_, nd in out)
    print('solved: %d/%d | raw leaves: %d (%.2f/resister) | cert_box calls: %d'
          % (len(keys) - len(nfail), len(keys), len(leaves),
             len(leaves) / max(1, len(keys)), nodes))
    depths = {}
    for l in leaves:
        depths[l['D']] = depths.get(l['D'], 0) + 1
    print('raw depth census: %s' % sorted(depths.items()))
    leaves, merged, rounds = union_merge(leaves)
    depths = {}
    for l in leaves:
        depths[l['D']] = depths.get(l['D'], 0) + 1
    print('after union-merge: %d leaves (%d merges, %d rounds); depth census %s'
          % (len(leaves), merged, rounds, sorted(depths.items())))
    if nfail:
        print('UNSOLVED (first 10): %s' % ([list(k) for k in nfail[:10]],))
    json.dump(leaves, open(N8 + '/bandwin_2529_split_leaves_v1.json', 'w'))
    print('%.1f s' % (time.time() - t0))


if __name__ == '__main__':
    main()
