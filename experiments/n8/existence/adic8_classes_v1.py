"""Base-8 form of the order-seven digit argument, tested exactly on 7-subsets of [1, N].

Class of d: w = floor(nu_2(d) / 3), cofactor m = d / 8^w (not divisible by 8; type r = nu_2(m) in {0,1,2}).
At level a and k odd, d is clear at k/8^a iff m is clear at level a - w (needs w < a).  Take a0 = w_max + 1.
Digit j of k (base 8, j = 0 lowest; digit 0 odd) decides class w = a0 - 1 - j: for L = a0 - w >= 2, runner m
is clear iff the top base-8 digit of m k mod 8^L lies in 1..6, i.e. (q + m s) mod 8 not in {0, 7}, where s is
digit L - 1 of k and q the top digit given the lower digits.  The top class (L = 1) is clear at every odd k.
Blocked values of s: type 0 or 1 blocks 2 of 8, type 2 blocks 0 or 4 (worst 4).  So a class whose worst-case
cost (2, 2, 4 by type) is at most 7 always leaves a free digit, whatever the lower digits: the GREEDY condition.

Reports: (i) sets passing the greedy condition that are not lonely at any odd k/8^a0 (must be 0, else the
digit analysis above is wrong); (ii) sets failing the greedy condition: how many are still lonely at level a0
by a joint choice of digits, and the class profiles of those needing a larger level."""
import itertools, sys
from collections import Counter
N = int(sys.argv[1]) if len(sys.argv) > 1 else 30
def nu2(d):
    v = 0
    while d % 2 == 0: d //= 2; v += 1
    return v
info = {}
for d in range(1, N + 1):
    v = nu2(d); w = v // 3; m = d >> (3 * w); info[d] = (w, m, v % 3)
cost = {0: 2, 1: 2, 2: 4}
maskcache = {}
def mask(d, a):
    key = (d, a)
    if key not in maskcache:
        P = 8 ** a; lo, hi = 8 ** (a - 1), 7 * 8 ** (a - 1); b = 0
        for k in range(1, P, 2):
            r = d * k % P
            if lo <= r <= hi: b |= 1 << k
        maskcache[key] = b
    return maskcache[key]
def lonely_at(S, a):
    b = -1
    for d in S:
        b &= mask(d, a)
        if not b: return False
    return True
greedy_pass = greedy_fail_bad = 0
fail_ok_a0 = 0; need_more = Counter(); profiles = Counter(); examples = {}
total = 0
for S in itertools.combinations(range(1, N + 1), 7):
    total += 1
    wmax = max(info[d][0] for d in S); a0 = wmax + 1
    cls = {}
    for d in S:
        w, m, r = info[d]
        if w < wmax: cls.setdefault(w, []).append(r)
    greedy = all(sum(cost[r] for r in rs) <= 7 for rs in cls.values())
    ok0 = lonely_at(S, a0)
    if greedy:
        greedy_pass += 1
        if not ok0: greedy_fail_bad += 1
        continue
    if ok0: fail_ok_a0 += 1; continue
    a = a0 + 1
    while a <= a0 + 3 and not lonely_at(S, a): a += 1
    need_more[a - a0] += 1
    prof = (wmax, tuple(sorted((w, tuple(sorted(rs))) for w, rs in cls.items())))
    profiles[prof] += 1
    examples.setdefault(prof, S)
print(f"7-subsets of [1,{N}]: {total}")
print(f"(i) greedy condition holds: {greedy_pass}; of these not lonely at any odd k/8^a0: {greedy_fail_bad}")
print(f"(ii) greedy condition fails: {total - greedy_pass}; lonely at level a0 by a joint choice: {fail_ok_a0};"
      f" needing level a0 + j (j: count; 4 = none up to a0 + 3): {sorted(need_more.items())}")
print("    class profiles needing a larger level (w_max, ((class w, types of its runners), ...)): count, example")
for prof, c in profiles.most_common(25):
    print("     ", prof, c, examples[prof])
