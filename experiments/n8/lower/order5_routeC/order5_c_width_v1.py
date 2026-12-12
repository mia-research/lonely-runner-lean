"""Width branch (d >= 2c): a decision tree in (x, y) whose leaves are pair cells (j, k): the closed
interval [max(1,(5j+1)x,(5k+1)y), min(4,(5j+4)x,(5k+4)y)] has length >= y = 1/c >= 2/d.
Leaves are Lean `pair_recip j k` (hypotheses lower + 2z <= upper follow from lower + y <= upper and
2z <= y). Float LP proposes; Lean re-proves every leaf hypothesis by linarith."""
import sys, json, math
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
sys.setrecursionlimit(100000)

def lpmax(cons, obj):  # cons: list of (cx, cy, c0) meaning cx x + cy y + c0 <= 0 ; obj (cx, cy, c0)
    A = [[c[0], c[1]] for c in cons]; b = [-c[2] for c in cons]
    res = linprog(c=[-obj[0], -obj[1]], A_ub=np.array(A, float), b_ub=np.array(b, float),
                  bounds=[(0, 1), (0, 1)], method="highs")
    if res.status != 0: return None
    return -res.fun + obj[2]

def conds(j, k):
    L = [(0, 0, 1), (5 * j + 1, 0, 0), (0, 5 * k + 1, 0)]
    U = [(0, 0, 4), (5 * j + 4, 0, 0), (0, 5 * k + 4, 0)]
    return [(l[0] - u[0], l[1] - u[1] + 1, l[2] - u[2]) for l in L for u in U]  # lower + y - upper <= 0

def find(cons):
    xl = -lpmax(cons, (-1, 0, 0)); xh = lpmax(cons, (1, 0, 0))
    yl = -lpmax(cons, (0, -1, 0)); yh = lpmax(cons, (0, 1, 0))
    cands = []
    for (x, y) in ((xl, yl), (xl, yh), (xh, yl), (xh, yh), ((xl + xh) / 2, (yl + yh) / 2)):
        if not (x > 0 and y > 0): continue
        for j in range(0, int(4 / x) // 5 + 2):
            for k in range(0, int(4 / y) // 5 + 2):
                lo = max(1, (5 * j + 1) * x, (5 * k + 1) * y); hi = min(4, (5 * j + 4) * x, (5 * k + 4) * y)
                cands.append((hi - lo - y, j, k))
    seen = set()
    for wdt, j, k in sorted(cands, reverse=True)[:40]:
        if (j, k) in seen: continue
        seen.add((j, k))
        if all(lpmax(cons, c) <= 1e-12 for c in conds(j, k)):
            return (j, k)
    return None

def frac_between(lo, hi):
    # simplest fraction in (lo, hi) near the middle
    m = (lo + hi) / 2
    for den in range(1, 100000):
        num = round(m * den)
        if lo + (hi - lo) * 0.25 < num / den < hi - (hi - lo) * 0.25:
            return F(num, den)
    return F(m).limit_denominator(10**6)

stats = dict(leaves=0, splits=0)
def best_cells(cons, top=6):
    xl = -lpmax(cons, (-1, 0, 0)); xh = lpmax(cons, (1, 0, 0))
    yl = -lpmax(cons, (0, -1, 0)); yh = lpmax(cons, (0, 1, 0))
    x, y = (xl + xh) / 2, (yl + yh) / 2
    cands = []
    for j in range(0, int(4 / x) // 5 + 2):
        for k in range(0, int(4 / y) // 5 + 2):
            lo = max(1, (5 * j + 1) * x, (5 * k + 1) * y); hi = min(4, (5 * j + 4) * x, (5 * k + 4) * y)
            cands.append((hi - lo - y, j, k))
    cands.sort(reverse=True)
    return [(j, k) for _, j, k in cands[:top]]

def build(cons, depth=0):
    if depth > 60:
        xl = -lpmax(cons, (-1, 0, 0)); xh = lpmax(cons, (1, 0, 0)); yl = -lpmax(cons, (0, -1, 0)); yh = lpmax(cons, (0, 1, 0))
        raise RuntimeError("deep b in [%r,%r] c in [%r,%r]" % (1/xh, 1/xl, 1/yh, 1/yl))
    w = find(cons)
    if w is not None:
        stats['leaves'] += 1
        return ('leaf', w)
    # split along the most violated constraint of the best cell at the centre, if it cuts the chamber
    for (j, k) in best_cells(cons):
        viol = [(lpmax(cons, c), c) for c in conds(j, k)]
        viol = [(v, c) for v, c in viol if v > 1e-12]
        for v, c in sorted(viol, reverse=True):
            lo = -lpmax(cons, (-c[0], -c[1], -c[2]))
            if lo < -1e-9:  # the line c = 0 crosses the chamber
                g = 1
                stats['splits'] += 1
                left = cons + [c]; right = cons + [(-c[0], -c[1], -c[2])]
                return ('split', 'lin', c, build(left, depth + 1), build(right, depth + 1))
    xl = -lpmax(cons, (-1, 0, 0)); xh = lpmax(cons, (1, 0, 0))
    yl = -lpmax(cons, (0, -1, 0)); yh = lpmax(cons, (0, 1, 0))
    if xh / xl >= yh / yl:
        m = frac_between(xl, xh); var = 0
    else:
        m = frac_between(yl, yh); var = 1
    stats['splits'] += 1
    c = (m.denominator, 0, -m.numerator) if var == 0 else (0, m.denominator, -m.numerator)
    left = cons + [c]; right = cons + [(-c[0], -c[1], -c[2])]
    return ('split', 'lin', c, build(left, depth + 1), build(right, depth + 1))

DOMS = {
  # cx x + cy y + c0 <= 0
  'WA': [(1, 0, -1), (-40, 0, 1), (-1, 1, 0), (1, -2, 0)],
  'WB': [(1, 0, -1), (-8, 0, 3), (-1, 2, 0), (0, -12, 1)],
}

def emit(t, out, ind, ctr):
    sp = " " * ind
    if t[0] == 'leaf':
        j, k = t[1]
        out.append(sp + "exact pair_recip %d %d hx hy hz" % (j, k) + " (by push_cast; linarith)" * 9)
        return
    _, _, c, L, R = t
    n = ctr[0]; ctr[0] += 1
    out.append(sp + "rcases le_total (%s) (%d : ℝ) with w%d | w%d" % (lhs(c), -c[2], n, n))
    out.append(sp + "· -- left"); emit(L, out, ind + 2, ctr)
    out.append(sp + "· -- right"); emit(R, out, ind + 2, ctr)

def lhs(c):
    parts = []
    if c[0]: parts.append("(%d) * x" % c[0])
    if c[1]: parts.append("(%d) * y" % c[1])
    return " + ".join(parts) if parts else "(0 : ℝ)"

def hyp(c):
    parts = []
    if c[0]: parts.append("(%d) * x" % c[0])
    if c[1]: parts.append("(%d) * y" % c[1])
    return "%s ≤ (%d : ℝ)" % (" + ".join(parts), -c[2])

if __name__ == "__main__":
    name = sys.argv[1]
    stats.update(leaves=0, splits=0)
    t = build(DOMS[name])
    print(json.dumps(dict(domain=name, **stats)))
    json.dump(dict(domain=name, cons=DOMS[name], stats=stats, tree=json.loads(json.dumps(t, default=str))), open("width_%s.json" % name, "w"))
    out = []; emit(t, out, 2, [0])
    hyps = " ".join("(d%d : %s)" % (i + 1, hyp(c)) for i, c in enumerate(DOMS[name]))
    hdr = ["set_option maxHeartbeats 0 in", "/-- Width tree %s (d ≥ 2c): a pair cell of length at least 1/c. -/" % name,
           "theorem width%s (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)" % name,
           "    %s (dz : 2 * z ≤ y) :" % hyps,
           "    ∃ R, 1 ≤ R ∧ R < 4 ∧ Lonely 5 {1, x⁻¹, y⁻¹, z⁻¹} (R / 5) := by"]
    open("width_%s.lean.part" % name, "w").write("\n".join(hdr + out) + "\n")
