#!/usr/bin/env python3
"""nstar6_fastclear_v1 -- the two-phase (numpy float steering + exact Fraction verification)
rewrite of win_pieces4/clear_components for the nstar6 tree emitter (2026-11-30).

Interface-identical to nstar6_tree_emit_v2's win_pieces4: same inputs, same outputs (exact
Fraction endpoints, same piece list, same order) -- bit-for-bit, verified by the diff harness
nstar6_diff_v1.py before switching.

Two-phase pattern:
  phase 1 (float steering): numpy float64 arc-endpoint scan per reading over the exact m-range
    (the m-range itself is computed EXACTLY from Fractions), filtered to the range with an
    expanded float margin (no precision loss: readings <= ~130, values <= ~10^4, margin 1e-9
    relative >> float64 error ~1e-13);
  phase 2 (exact): the surviving endpoints are recomputed as exact Fractions (same formulas),
    merged across readings (exact sort), and the sweep extracts the clear components exactly.
  The extracted components are mathematically the same closed intervals the sequential
  intersection produces -- identical exact endpoints.
Reading 1 is dropped from the intersection: its good set over R0 u R1 is the whole range
([1/6,5/6] u [7/6,11/6] are exactly its good arcs), so intersecting with it is the identity.
"""
import numpy as np
from fractions import Fraction as F

Q = F(1, 6)
RANGES = ((F(1, 6), F(5, 6)), (F(7, 6), F(11, 6)))


def _arcs_exact(x, lo, hi):
    """All good arcs [ (m+1/6)/x, (m+5/6)/x ] of reading x intersecting [lo, hi], exact,
    as a sorted list of (start, end).  m-range computed exactly; endpoints exact."""
    xF = F(x)
    m_lo = int((lo * xF) // 1) - 2
    m_hi = int((hi * xF) // 1) + 2
    out = []
    # phase 1: float steering over the m-range (numpy, one shot)
    m_arr = np.arange(m_lo, m_hi + 1, dtype=np.float64)
    xf = float(x)
    starts_f = (m_arr + 1.0 / 6.0) / xf
    ends_f = (m_arr + 5.0 / 6.0) / xf
    lo_f, hi_f = float(lo), float(hi)
    # expanded float filter: keep arcs whose float endpoints touch the expanded range
    margin = 1e-9 * max(1.0, hi_f)
    keep = (ends_f > lo_f - margin) & (starts_f < hi_f + margin)
    idx = np.nonzero(keep)[0]
    # phase 2: exact endpoints for survivors only
    for i in idx:
        m = F(int(m_arr[i]))
        s = (m + Q) / xF
        e = (m + 5 * Q) / xF
        if e <= lo or s >= hi:
            continue  # exact clip: arc entirely outside
        s_c = s if s > lo else lo
        e_c = e if e < hi else hi
        if e_c > s_c:
            out.append((s_c, e_c))
    return out


def fast_clear_components(S, lo, hi):
    """Exact clear components of the reading set S over [lo, hi] (closed intervals),
    via the two-phase event sweep.  Identical to the sequential-intersection result."""
    # reading 1 is good on the whole of R0 u R1 (both ranges are its own good arcs):
    # drop it -- intersecting with it is the identity on our ranges (asserted numerically).
    readings = S[1:]  # drop reading 1 only (index 0); equal readings (e.g. a = 1) stay in:
    # their arcs are real constraints (x = 1 has arcs, but over R0 u R1 reading x = 1 is good
    # everywhere, so the intersection with x = 1 is the identity -- same for a = 1).
    # Note: a reading x = 1 OTHER than reading 1 (i.e. a = 1) also imposes nothing on R0 u R1,
    # so dropping duplicates of 1 from the intersection is mathematically exact too.
    readings = [x for x in readings if x != 1]
    # phase 1: float events for all readings (one numpy shot each)
    ev_f = []
    exact_events = []
    for idx, x in enumerate(readings):
        xF = F(x)
        m_lo = int((lo * xF) // 1) - 2
        m_hi = int((hi * xF) // 1) + 2
        m_arr = np.arange(m_lo, m_hi + 1, dtype=np.float64)
        xf = float(x)
        starts_f = (m_arr + 1.0 / 6.0) / xf
        ends_f = (m_arr + 5.0 / 6.0) / xf
        lo_f, hi_f = float(lo), float(hi)
        margin = 1e-9 * max(1.0, hi_f)
        keep = (ends_f > lo_f - margin) & (starts_f < hi_f + margin)  # ARC-level: arc
        # intersects the range iff end > lo and start < hi (events of non-intersecting arcs
        # are useless; arcs clipping the boundary get start/end events at the clipped values)
        for i in np.nonzero(keep)[0]:
            m = F(int(m_arr[i]))
            s = (m + Q) / xF
            e = (m + 5 * Q) / xF
            if e <= lo or s >= hi:
                continue  # exact clip: arc entirely outside (float filter false-positive)
            s_c = s if s > lo else lo
            e_c = e if e < hi else hi
            exact_events.append((s_c, 1, idx))
            exact_events.append((e_c, -1, idx))
    # phase 2: exact sort (merge of the per-reading monotone sequences -- plain sort is fine)
    exact_events.sort(key=lambda t: (t[0], t[1]))
    # sweep: active-count over readings; state between consecutive events is constant
    n_r = len(readings)
    active = [False] * n_r
    good_all = all(not a for a in active) is False  # all() helper below
    comps = []
    prev = lo
    cur = None
    # initial state at lo: reading active iff its arc covers lo (exact test)
    for idx, x in enumerate(readings):
        xF = F(x)
        f = (lo * xF) % 1
        active[idx] = Q <= f <= 5 * Q
    i = 0
    E = exact_events
    while i < len(E):
        v = E[i][0]
        # the state on [prev, v] is the current `active`: open a component if all-active
        if sum(active) == n_r and cur is None:
            cur = prev
        # process all events at this value (order within the value is irrelevant to the
        # post-state; ends before starts keeps the boundary convention: closed components)
        while i < len(E) and E[i][0] == v:
            active[E[i][2]] = (E[i][1] == 1)
            i += 1
        # if the post-event state left all-active, the component closes at v
        if cur is not None and sum(active) != n_r:
            comps.append((cur, v))
            cur = None
        prev = v
    if cur is not None:
        comps.append((cur, hi))
    return comps


def fast_win_pieces4(a, b, c, target):
    """Interface-identical to nstar6_tree_emit_v2.win_pieces4 (exact, same order)."""
    S = [F(1), a, b, c]
    out = []
    for lo, hi in RANGES:
        for (t0, t1) in fast_clear_components(S, lo, hi):
            if t1 - t0 >= target:
                ms = []
                ok = True
                for x in S[1:]:
                    p0, p1 = x * t0, x * t1
                    mm = int(p0 // 1)
                    found = None
                    for m in (mm - 1, mm, mm + 1):
                        if p0 >= m + Q and p1 <= m + F(5, 6):
                            found = m
                            break
                    if found is None:
                        ok = False
                        break
                    ms.append(found)
                if ok:
                    out.append((t0, t1, ms))
    return out


def certify_fast(cell, cap=None, targets=((None, None),)):
    """Center-first certification with identical-decision fallback.

    Fast path: the cell CENTER's maximal windows (one win_pieces4 per cap), corner-checked.
    A center piece holding at all corners would also be found by the full grid sweep (the
    center is in every grid), so a fast-path certification implies the old certify certifies
    (same decision).  On fast-path failure the caller falls back to the identical old sweep.
    Returns (certified_piece_dict, "fast") or (None, None)."""
    (a0, a1), (d0, d1), (e0, e1) = cell
    ac, d1c, ec = (a0 + a1) / 2, (d0 + d1) / 2, (e0 + e1) / 2
    bc, cc = ac + d1c, ac + d1c + ec
    for (capv, _) in targets:
        tgt = F(2) / (3 * cc) if capv is None else F(1) / (3 * capv * cc)
        for (t0, t1, ms) in fast_win_pieces4(ac, bc, cc, tgt):
            pc = piece_conditions(t0, t1, ms, capv)
            if corner_ok(pc, cell):
                return ({"type": ("inf" if capv is None else f"cap{capv}"),
                         "t0": t0, "t1": t1, "ms": list(ms), "center": (ac, d1c, ec)},
                        "fast")
    return (None, None)


def piece_conditions(t0, t1, ms, K):
    """Same conditions as nstar6_tree_emit_v2.piece_conditions (linear in (a, d1, e))."""
    xs = [(1, 0, 0), (1, 1, 0), (1, 1, 1)]
    out = []
    for i, m in enumerate(ms):
        x = xs[i]
        out.append(((t0 * x[0], t0 * x[1], t0 * x[2]), -(m + Q)))
        out.append(((-t1 * x[0], -t1 * x[1], -t1 * x[2]), (m + F(5, 6))))
    L = t1 - t0
    if K is None:
        out.append(((3 * L, 3 * L, 3 * L), F(-2)))
    else:
        out.append(((3 * K * L, 3 * K * L, 3 * K * L), F(-1)))
    return out


def holds(con, v):
    return con[0][0] * v[0] + con[0][1] * v[1] + con[0][2] * v[2] + con[1] >= 0


def corner_ok(pc, cell):
    (a0, a1), (d0, d1), (e0, e1) = cell
    for a in (a0, a1):
        for d1 in (d0, d1):
            for e in (e0, e1):
                for cn in pc:
                    if not holds(cn, (a, d1, e)):
                        return False
    return True
