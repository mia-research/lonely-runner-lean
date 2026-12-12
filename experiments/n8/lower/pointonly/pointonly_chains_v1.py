"""Mechanism of the point-only reading sets (E1060). For each set: the chain of blocks covering (0,1/2] (block of reading K
at centre j/K is the open interval ((8j-1)/(8K), (8j+1)/(8K))), consecutive overlaps, and the touching points with the
reading that exits (right end of a block) and the reading that enters (left end). Also the speeds of one arrangement
realising the set for one subject (positive speeds). Exact Fractions. Usage: python3 pointonly_chains_v1.py"""
from fractions import Fraction as F
SETS = [(1, 2, 3, 4, 5, 6, 7), (1, 2, 3, 4, 5, 7, 12), (1, 4, 5, 6, 7, 11, 13)]

def chain(Ks):
    blocks = sorted({((8 * j - 1) / F(8 * K), (8 * j + 1) / F(8 * K), K, F(j, K)) for K in set(Ks)
                     for j in range(0, K // 2 + 2)}, key=lambda b: (b[0], -b[1]))
    R = F(0); out = []; touches = []; last = None
    for l, r, K, c in blocks:
        if R >= F(1, 2): break
        if r <= R: continue                      # inside what is covered
        if l > R: return None, None              # gap
        if l == R and R > 0: touches.append((R, last, K))
        out.append((K, c, l, r)); R = r; last = K
    return out, touches

for Ks in SETS:
    ch, to = chain(Ks)
    s = max(Ks) + 1
    print(f"{Ks}: one arrangement, subject speed {s}: speeds {sorted([s] + [s - K for K in Ks])}")
    print("  chain (reading, centre, block):", " ".join(f"{K}@{c}" for K, c, l, r in ch))
    print("  touching points (point, exiting reading, entering reading):", [(str(p), a, b) for p, a, b in to])
    # Farey test: consecutive centres a/b, c/d (lowest terms) with blocks of readings K, K'
    gaps = [(ch[i][0], ch[i][1], ch[i+1][0], ch[i+1][1], ch[i][3] - ch[i+1][2]) for i in range(len(ch) - 1)]
    print("  overlaps (reading, centre, next reading, next centre, overlap):",
          " ".join(f"{a}@{b}|{c}@{d}:{e}" for a, b, c, d, e in gaps))
    # overlap rule: centres j/K < j'/K', D = K j' - j K'; overlap iff K + K' > 8D, touch iff = 8D
    rule = []
    for (K, c, l, r), (K2, c2, l2, r2) in zip(ch, ch[1:]):
        j, j2 = c * K, c2 * K2; D = K * j2 - j * K2
        kind = "overlap" if K + K2 > 8 * D else ("touch" if K + K2 == 8 * D else "gap")
        ok = (kind == "overlap") == (r > l2) and (kind == "touch") == (r == l2)
        rule.append((K, K2, D, K + K2, kind, ok))
    print("  rule (K, K', D, K+K', kind, agrees with the blocks):", rule)
    print("  rule agrees at every consecutive pair:", all(x[-1] for x in rule))
