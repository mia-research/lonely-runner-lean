"""Exact checks of two colleague notes relayed 2026-12-13: multi-interval handover (AP bridge, 25/24 cone) and the
gate-spanning chamber (W = 13d - 17c dichotomy).  Fractions only; sampled points are diagnostics, not the proof."""
import random
from fractions import Fraction as F
from order6_clearset_v1 import clear_set
n = 6
def blockers(rs, R):
    out = []
    for nm, q in rs:
        v = q * R; l = round(v / n)
        if abs(v - n * l) < 1: out.append((nm, l, F(n * l + 1) / q))
    return out
def cascade(rs, R=F(1), cap=200):
    path = []
    for _ in range(cap):
        bl = blockers(rs, R)
        if not bl: return path, R
        path.append((R, tuple(sorted(z[0] for z in bl)))); R = max(z[2] for z in bl)
    return None
named = lambda v: list(zip(['1', 'b', 'c', 'd', 'e'], v))
rnd = lambda a, b, D=10**5: a + (b - a) * F(random.randint(0, D), D)
random.seed(7)
# Chamber: b=2, 615/212<=c<=3, 37/10<=d<19/5, 5<e<=501/100
pre = ['e', 'd', 'c', 'e', 'b', None, 'e', 'c']    # setters along the common prefix (state 7/2 has {e} or {d,e}, setter e)
bad = 0; N = 0; walls = 0; outcomes = {}
pts = []
for _ in range(4000):
    c = rnd(F(615, 212), F(3)); d = rnd(F(37, 10), F(19, 5) - F(1, 10**6)); e = rnd(F(5) + F(1, 10**6), F(501, 100))
    pts.append((c, d, e))
for _ in range(300):   # wall points 13d = 17c
    d = rnd(F(37, 10), F(19, 5) - F(1, 10**6)); c = 13 * d / 17
    if F(615, 212) <= c <= 3: pts.append((c, d, rnd(F(5) + F(1, 10**6), F(501, 100)))); walls += 1
pts += [(F(615, 212), F(805, 212), F(996, 199)), (F(3), F(37, 10), F(501, 100))]
for c, d, e in pts:
    N += 1
    v = [F(1), F(2), c, d, e]; path, R = cascade(named(v))
    W = 13 * d - 17 * c
    exp_states = [F(1), 7 / e, 7 / d, 7 / c, 13 / e, F(7, 2), 19 / e]
    ok = [p[0] for p in path[:7]] == exp_states
    if W <= 0: ok = ok and len(path) == 7 and R == 13 / c
    else: ok = ok and len(path) == 10 and [p[0] for p in path[7:]] == [13 / c, 19 / d, F(7)] and R == 37 / e
    bl72 = path[5][1]; ok = ok and bl72 == (('d', 'e') if d < F(26, 7) else ('e',))
    if not ok: bad += 1
    outcomes[W <= 0] = outcomes.get(W <= 0, 0) + 1
print("chamber: %d points (%d on the wall), mismatches with the note's dichotomy: %d, W<=0: %d, W>0: %d" % (N, walls, bad, outcomes.get(True, 0), outcomes.get(False, 0)))
# AP bridge, (1,2,3,4,e), 5<e<=51/10
bad = 0
for _ in range(2000):
    e = rnd(F(5) + F(1, 10**6), F(51, 10)); v = [F(1), F(2), F(3), F(4), e]
    path, R = cascade(named(v)); st = [p[0] for p in path]
    ok = 13 / e in st and F(5, 2) < 13 / e < F(7, 2) and dict(path)[13 / e] == ('b',) and F(7, 2) in st and dict(path)[F(7, 2)] != () and R == 25 / e
    bad += not ok
print("AP bridge: 2000 values of e, mismatches: %d" % bad)
# near-minimum cone 1 <= b <= 25/24, any c<=d<=e: clear instant in [1,5)
bad = 0
for _ in range(3000):
    b = rnd(F(1), F(25, 24)); c = b * rnd(F(1), F(30)); d = c * rnd(F(1), F(30)); e = d * rnd(F(1), F(30))
    cs = clear_set(n, [F(1), b, c, d, e], F(1), F(5)); bad += not any(a < 5 for a, _ in cs)
print("25/24 cone: 3000 inputs, without a clear instant in [1,5): %d" % bad)
# targeted W > 0 part: c in [615/212, 247/85), d in (17c/13, 19/5)
bad = 0; N = 0
for _ in range(1500):
    c = rnd(F(615, 212), F(247, 85) - F(1, 10**7)); d = rnd(17 * c / 13 + F(1, 10**9), F(19, 5) - F(1, 10**9)); e = rnd(F(5) + F(1, 10**6), F(501, 100))
    if not (F(37, 10) <= d): continue
    N += 1; path, R = cascade(named([F(1), F(2), c, d, e]))
    st = [p[0] for p in path]
    bad += not (len(path) == 10 and st[:7] == [F(1), 7 / e, 7 / d, 7 / c, 13 / e, F(7, 2), 19 / e] and st[7:] == [13 / c, 19 / d, F(7)] and R == 37 / e)
print("chamber W>0 targeted: %d points, mismatches: %d" % (N, bad))
