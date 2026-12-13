"""Exact supremum of the landing over the chamber of one cascade word (search-free; LP).

Model: order n, readings x_0 = 1 <= x_1 <= ... (units of d_min), R = n t d_min.  Fix an instance's
actual word (setter, lap) and the lap of every reading at every visited R.  Every condition
  - y blocked at R_i = (n l + 1)/x:   (n m - 1) x < (n l + 1) y < (n m + 1) x
  - y clear at the landing:           (n m + 1) x <= (n l + 1) y <= (n m + n - 1) x
  - another blocked y exits no later: (n m + 1) x <= (n l + 1) y   (exit of y <= exit of x)
is linear and homogeneous in the readings.  The landing is R = (n l* + 1)/x*, so maximising it on the
chamber is minimising x* (x_0 = 1).  Strict inequalities are relaxed to <=; the LP optimum is the
supremum over the closed chamber.  The optimum vertex is then solved exactly from its active rows."""
import sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def trace(r, n):
    R = F(1); states = []; w = []
    while True:
        st = []
        for j, y in enumerate(r):
            m = round(y * R / n); blk = abs(y * R - n * m) < 1
            st.append((j, m if blk else (y * R // n), blk))   # clear: m = floor(yR/n), window [nm+1, nm+n-1]
        states.append((R, w[-1] if w else None, st))
        bl = [((n * m + 1) / r[j], j, m) for j, m, b in st if b]
        if not bl: return R, w, states
        ex, j, m = max(bl); w.append((j, m)); R = ex

def chamber_rows(r, n):
    """rows (a, kind) with a . x <= 0 (kind 'le') ; x indices over all readings."""
    R, w, states = trace(r, n); k = len(r); rows = []
    def vec(pairs):
        v = [F(0)] * k
        for j, c in pairs: v[j] += c
        return v
    for i, (Ri, prev, st) in enumerate(states):
        # R_i = (n l + 1)/x_s with (s, l) = prev, or R_0 = 1 = (1)/x_0 (x_0 = 1): use s = 0, coefficient 1
        s, num = (0, F(1)) if prev is None else (prev[0], F(n * prev[1] + 1))
        for j, m, b in st:
            if b:   # (n m - 1) x_s <= num * y_j <= (n m + 1) x_s
                rows.append(vec([(s, F(n * m - 1)), (j, -num)])); rows.append(vec([(j, num), (s, -F(n * m + 1))]))
            else:   # clear: (n m + 1) x_s <= num y_j <= (n m + n - 1) x_s
                rows.append(vec([(s, F(n * m + 1)), (j, -num)])); rows.append(vec([(j, num), (s, -F(n * m + n - 1))]))
        if i + 1 < len(states):
            js, ls = w[i]
            for j, m, b in st:   # every blocked exit <= the chosen exit: (n m + 1)/y_j <= (n ls + 1)/x_js
                if b and j != js:
                    rows.append(vec([(js, F(n * m + 1)), (j, -F(n * ls + 1))]))
    for j in range(k - 1): rows.append(vec([(j, F(1)), (j + 1, F(-1))]))   # x_j <= x_{j+1}
    return R, w, rows

def solve(r, n):
    R, w, rows = chamber_rows(r, n)
    js, ls = w[-1]; k = len(r)
    A = np.array([[float(a) for a in row] for row in rows]); b = np.zeros(len(rows))
    c = np.zeros(k); c[js] = 1.0
    bounds = [(1, 1)] + [(1, None)] * (k - 1)
    res = linprog(c, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    x = res.x
    act = [row for row, a in zip(rows, A) if abs(a @ x) < 1e-7]
    # exact vertex: solve active rows + x_0 = 1 by least squares over rationals (pick independent rows)
    M = [row for row in act] + [[F(1)] + [F(0)] * (k - 1)]
    rhs = [F(0)] * len(act) + [F(1)]
    sol = exact_solve(M, rhs, k)
    return R, w, res, x, sol, (n * ls + 1), js

def exact_solve(M, rhs, k):
    # Gaussian elimination over Fractions on the (possibly overdetermined) consistent system
    rows = [list(r) + [b] for r, b in zip(M, rhs)]
    piv = []; r0 = 0
    for col in range(k):
        p = next((i for i in range(r0, len(rows)) if rows[i][col] != 0), None)
        if p is None: continue
        rows[r0], rows[p] = rows[p], rows[r0]
        pv = rows[r0][col]; rows[r0] = [a / pv for a in rows[r0]]
        for i in range(len(rows)):
            if i != r0 and rows[i][col] != 0:
                f = rows[i][col]; rows[i] = [a - f * b for a, b in zip(rows[i], rows[r0])]
        piv.append(col); r0 += 1
    if len(piv) < k: return None
    return [rows[i][k] for i in range(k)]

if __name__ == "__main__":
    n = 6
    r = [F(1), F("2.38829"), F("2.89478"), F("3.79955"), F("5.00003")]
    R, w, res, x, sol, num, js = solve(r, n)
    print("instance landing", R, float(R), "word", w)
    print("LP status", res.status, "min x_setter", res.fun, "-> sup R", num / res.fun, "laps", num / res.fun / n)
    print("LP vertex (float)", [round(v, 6) for v in x])
    if sol:
        print("exact vertex", [str(v) for v in sol], "sup R =", num / sol[js], "=", float(num / sol[js]),
              "laps", num / sol[js] / n, "=", float(num / sol[js] / n))
    else:
        print("active rows do not fix a vertex (optimum face not a point); float value above")

def certify(r, n):
    """Exact optimality certificate.  Primal: min x_s s.t. A x <= 0, x_0 = 1, x_j >= 1 (j >= 1).
    Dual multipliers y >= 0 (rows), nu_j >= 0 (x_j >= 1), mu free (x_0 = 1) with
      e_s = -A^T y + mu e_0 + sum nu_j e_j  (exactly)  give  x_s >= mu + sum nu_j  for every feasible x.
    Multipliers are read from HiGHS, rationalised, and the identity is checked in exact arithmetic."""
    R, w, rows = chamber_rows(r, n); js, ls = w[-1]; k = len(r)
    A = np.array([[float(a) for a in row] for row in rows])
    c = np.zeros(k); c[js] = 1.0
    res = linprog(c, A_ub=A, b_ub=np.zeros(len(rows)), bounds=[(1, 1)] + [(1, None)] * (k - 1), method="highs")
    y = [F(-v).limit_denominator(10**6) for v in res.ineqlin.marginals]
    if any(v < 0 for v in y): return None
    resid = [F(int(j == js)) + sum(y[i] * rows[i][j] for i in range(len(rows))) for j in range(k)]
    mu = resid[0]; nu = resid[1:]
    if any(v < 0 for v in nu): return None
    bound = mu + sum(nu)
    return bound, F(n * ls + 1) / bound, y

if __name__ == "__main__":
    out = certify([F(1), F("2.38829"), F("2.89478"), F("3.79955"), F("5.00003")], 6)
    if out:
        bound, supR, y = out
        print("CERTIFIED: every reading vector in the closed chamber has setter >=", bound,
              "so R <=", supR, "=", float(supR), "; laps <=", supR / 6, "; rows with y > 0:", sum(v > 0 for v in y))
    else:
        print("certificate not obtained from rationalised multipliers")
