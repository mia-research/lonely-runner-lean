"""Does every set of n-1 positive integers in [1, N] have a lonely instant of the form k / n^a (0 < k < n^a)?
Exact (integers): the reading of d at k/n^a is d*k mod n^a; clear at 1/n iff it lies in [n^(a-1), (n-1) n^(a-1)].
Order 7 (sanity: the native order-seven proof finds its instants in this family) and order 8.
Reports, per order, the number of sets first settled at each level a, and the sets settled at no level a <= amax."""
import itertools, sys
def run(n, N, amax):
    first = [0] * (amax + 2); fails = []
    masks = []
    for a in range(1, amax + 1):
        P = n ** a; lo, hi = n ** (a - 1), (n - 1) * n ** (a - 1)
        m = {}
        for d in range(1, N + 1):
            b = 0
            for k in range(1, P):
                r = d * k % P
                if lo <= r <= hi: b |= 1 << k
            m[d] = b
        masks.append(m)
    full = 0
    for S in itertools.combinations(range(1, N + 1), n - 1):
        full += 1
        for a in range(amax):
            m = masks[a]; b = m[S[0]]
            for d in S[1:]:
                b &= m[d]
                if not b: break
            if b: first[a + 1] += 1; break
        else:
            fails.append(S)
    print(f"order {n}, sets of {n-1} in [1,{N}]: {full}; first settled at a = 1..{amax}:", first[1:amax + 1],
          f"; settled at no a <= {amax}: {len(fails)}", fails[:12])
run(7, 30, 3)
run(8, 30, 4)
