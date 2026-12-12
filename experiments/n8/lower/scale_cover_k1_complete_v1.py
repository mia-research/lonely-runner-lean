"""Complete finite check, order eight, max 2-adic valuation <= 3 (k <= 1).
Claim tested: every seven integer readings with every 2-adic valuation <= 3 have a clear odd
numerator u / 2^(j+3) for some j in {0,1,2,3,4} (threshold 1/8: u K mod 2^(j+3) in [2^j, 7*2^j]).
Reductions (each [P], stated in the note):
 (a) clearance at scales j <= 4 depends only on K mod 128;
 (b) each reading may be replaced by its negative (distance to the integers is symmetric);
 (c) all readings may be multiplied by one odd c (u -> u c permutes the odd numerators of a scale);
 (d) if every reading is even, K = 2K' with valuations <= 2: four_high at k = 0 gives a clear odd
     numerator u/8 for K', i.e. u/16 for K (scale j = 1). So some reading is odd; by (c) it is 1.
Search: depth-first over multisets of six further residue classes mod 128 up to sign, valuation
<= 3, with bitmask unions per scale and the bound "uncovered <= remaining * most a reading blocks".
Prints any seven-tuple covered at all five scales. Exact integers.
"""
import sys, time
SC = range(0, 5)
M = {j: 2 ** (j + 3) for j in SC}; D = {j: 2 ** j for j in SC}
U = {j: list(range(1, M[j], 2)) for j in SC}
FULL = {j: (1 << len(U[j])) - 1 for j in SC}

def nu2(x):
    s = 0
    while x % 2 == 0: x //= 2; s += 1
    return s

def mask(r, j):
    m = 0
    for i, u in enumerate(U[j]):
        x = (u * r) % M[j]
        if not (D[j] <= x <= 7 * D[j]): m |= 1 << i
    return m

classes = [r for r in range(1, 65) if nu2(r) <= 3]      # residues mod 128 up to sign, nonzero mod 16
MASK = {r: {j: mask(r, j) for j in SC} for r in classes}
MAXB = {j: max(bin(MASK[r][j]).count("1") for r in classes) for j in SC}
print("classes", len(classes), "max blocked per reading by scale", MAXB, flush=True)

found = []; nodes = 0
def dfs(start, depth, cov):
    global nodes
    nodes += 1
    rem = 7 - depth
    for j in SC:
        if bin(FULL[j] & ~cov[j]).count("1") > rem * MAXB[j]:
            return
    if rem == 0:
        found.append(tuple(chosen)); return
    for idx in range(start, len(classes)):
        r = classes[idx]
        chosen.append(r)
        dfs(idx, depth + 1, {j: cov[j] | MASK[r][j] for j in SC})
        chosen.pop()

t0 = time.time()
chosen = [1]
dfs(0, 1, {j: MASK[1][j] for j in SC})
print(f"nodes {nodes}; seven-tuples covered at every scale j = 0..4: {len(found)}; seconds {time.time()-t0:.1f}")
for f in found[:20]: print("  ", f)
