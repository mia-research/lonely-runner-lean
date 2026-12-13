"""Dyadic form of the order-seven digit argument, exact, on 7-subsets of [1, N].

Instants t = k / 2^b, k odd.  Speed d = 2^v u (u odd) reads u k / 2^L mod 1 with L = b - v.  L <= 0: blocked.
L = 1, 2, 3: the reading is an odd multiple of 1/2^L, at distance >= 1/8 from the integers: clear.
L >= 4: clear iff the top three bits of (u k mod 2^L) are neither 000 nor 111.  Take b0 = v_max + 1, so the
three highest classes v_max, v_max - 1, v_max - 2 are clear at every odd k; class v <= v_max - 3 is decided at
bit L - 1 = b0 - 1 - v of k, where setting that bit adds 4 to the top-three-bit value: one runner blocks at
most one of the two values.  BINARY GREEDY: every decided class has at most one runner -> a free bit at each
step, so the set is lonely at some odd k / 2^b0.
Reports: (i) binary greedy holds but no odd k / 2^b0 is lonely (must be 0); (ii) the rest: lonely at b0 by a
joint choice, or the least b > b0, with the profile of decided classes (counts per class, by distance from
v_max) for those needing b > b0."""
import itertools, sys
from collections import Counter
N = int(sys.argv[1]) if len(sys.argv) > 1 else 30
def nu2(d):
    v = 0
    while d % 2 == 0: d //= 2; v += 1
    return v
V = {d: nu2(d) for d in range(1, N + 1)}
cache = {}
def mask(d, b):
    if (d, b) not in cache:
        P = 2 ** b; m = 0
        for k in range(1, P, 2):
            r = d * k % P
            if P <= 8 * r <= 7 * P: m |= 1 << k
        cache[(d, b)] = m
    return cache[(d, b)]
def lonely_at(S, b):
    m = -1
    for d in S:
        m &= mask(d, b)
        if not m: return False
    return True
tot = gpass = gbad = joint = 0; more = Counter(); prof = Counter(); ex = {}
for S in itertools.combinations(range(1, N + 1), 7):
    tot += 1
    vmax = max(V[d] for d in S); b0 = vmax + 1
    dec = Counter(vmax - V[d] for d in S if V[d] <= vmax - 3)
    ok0 = lonely_at(S, b0)
    if all(c <= 1 for c in dec.values()):
        gpass += 1; gbad += (not ok0); continue
    if ok0: joint += 1; continue
    b = b0 + 1
    while b <= b0 + 6 and not lonely_at(S, b): b += 1
    more[b - b0] += 1
    p = tuple(sorted(dec.items())); prof[p] += 1; ex.setdefault(p, S)
print(f"7-subsets of [1,{N}]: {tot}")
print(f"(i) binary greedy holds: {gpass}; of these not lonely at any odd k/2^b0: {gbad}")
print(f"(ii) binary greedy fails: {tot - gpass}; lonely at b0 by a joint choice: {joint}; needing b0 + j (7 = none up to b0 + 6): {sorted(more.items())}")
print("    decided-class profiles needing b > b0 ((v_max - v, runners), ...): count, example")
for p, c in prof.most_common(20): print("     ", p, c, ex[p])
