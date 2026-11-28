"""Exact Python model of Fresh/TailStrip49Compute.lean (Nat arithmetic),
for the four width accepts.  The Lean kernel re-checks every certificate,
so any mismatch here is caught there; this model is only the extractor.

Mirror of the Lean definitions (all arithmetic on Nat, Nat subtraction
truncated at 0):
  scale minTop maxTop Ratio Cell Box slowStep cells windowCheck faceCheck
  slowCheck wideCell widthCover cappedWidthCover paddedWidthCover widest
  mid left right coverWith centerFace root checkFirstWith rootTuples.
"""

SCALE = 8388608
MIN_TOP = 49 * SCALE
MAX_TOP = 51 * SCALE


def ns(a, b):
    """Nat subtraction."""
    return a - b if a >= b else 0


class R:
    """Ratio: the real number n/d (n, d Nat)."""
    __slots__ = ("n", "d")

    def __init__(self, n, d):
        self.n = n
        self.d = d

    def le(self, q):
        return self.n * q.d <= q.n * self.d


def rmax(p, q):
    return q if p.le(q) else p


def rmin(p, q):
    return p if p.le(q) else q


class Box:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo = lo  # list of 5 Nat
        self.hi = hi  # list of 5 Nat


def center_face(k):
    return (max(SCALE, (2 * k - 1) * SCALE), min(MAX_TOP, (2 * k + 1) * SCALE))


def root_box(a, b, c, d, e):
    fs = [center_face(x) for x in (a, b, c, d, e)]
    return Box([f[0] for f in fs], [f[1] for f in fs])


def widest(box):
    k = 0
    for i in range(5):
        if (box.hi[i] - box.lo[i]) * box.lo[k] > (box.hi[k] - box.lo[k]) * box.lo[i]:
            k = i
    return k


def mid(box, i):
    return (box.lo[i] + box.hi[i]) // 2


def left(box, i):
    return Box(list(box.lo), [mid(box, i) if j == i else box.hi[j] for j in range(5)])


def right(box, i):
    return Box([mid(box, i) if j == i else box.lo[j] for j in range(5)], list(box.hi))


def slow_step(box, i, cells):
    out = []
    hi_i = box.hi[i]
    lo_i = box.lo[i]
    for (c, clo_code, chi_code) in cells:
        start = ns((c.lo.n * hi_i) // c.lo.d, 7) // 8
        stop = ns((c.hi.n * lo_i) // c.hi.d, 1) // 8
        for j in range(start, stop + 1):
            qlo = R(8 * j + 1, lo_i)
            qhi = R(8 * j + 7, hi_i)
            lo = rmax(c.lo, qlo)
            hi = rmin(c.hi, qhi)
            if lo.le(hi):
                nlo = 128 * i + j if lo is qlo else clo_code
                nhi = 128 * i + j if hi is qhi else chi_code
                out.append((Cell(lo, hi), nlo, nhi))
    return out


class Cell:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi


def cells(box):
    acc = [(Cell(R(1, SCALE), R(7, SCALE)), 640, 640),
           (Cell(R(9, SCALE), R(15, SCALE)), 641, 641)]
    for i in range(5):
        acc = slow_step(box, i, acc)
    return acc


def window_check(c):
    one = R(1, SCALE)
    seven = R(7, SCALE)
    nine = R(9, SCALE)
    fifteen = R(15, SCALE)
    return (c.lo.n > 0 and c.hi.n > 0 and c.lo.d > 0 and c.hi.d > 0
            and one.le(c.lo) and c.lo.le(c.hi) and c.hi.le(fifteen)
            and (c.hi.le(seven) or nine.le(c.lo)))


def face_check(c, lo, hi):
    j = ns(c.lo.n * lo, c.lo.d) // (8 * c.lo.d)
    return ((8 * j + 1) * c.lo.d <= c.lo.n * lo
            and c.hi.n * hi <= (8 * j + 7) * c.hi.d)


def slow_check(box, c):
    return window_check(c) and all(face_check(c, box.lo[i], box.hi[i]) for i in range(5))


def wide_cell(den, c):
    return (c.hi.d * c.lo.d + (den * SCALE) * c.lo.n * c.hi.d
            <= (den * SCALE) * c.hi.n * c.lo.d)


def width_cover(den, box):
    for (c, _, _) in cells(box):
        if wide_cell(den, c) and slow_check(box, c):
            return True
    return False


def clip_box(cap, box):
    return Box(list(box.lo), [min(cap * SCALE, box.hi[i]) for i in range(5)])


def capped_width_cover(cap, den, box):
    if cap * SCALE < box.lo[4]:
        return True
    return width_cover(den, clip_box(cap, box))


def pad_box(copies, box):
    return Box(list(box.lo),
               [SCALE if i < copies else box.hi[i] for i in range(5)])


def padded_width_cover(copies, cap, den, box):
    for i in range(5):
        if i < copies and SCALE < box.lo[i]:
            return True
    return capped_width_cover(cap, den, pad_box(copies, box))


# The four accepts, as (copies, cap, den):
ACCEPTS = {
    "smallSlow": (0, 17, 25),    # cappedWidthCover 17 25
    "slowCap51": (0, 51, 64),    # cappedWidthCover 51 64
    "twoFast": (1, 17, 10),      # paddedWidthCover 1 10
    "threeFast": (2, 17, 6),     # paddedWidthCover 2 6
}


def accept(which, box):
    copies, cap, den = ACCEPTS[which]
    if copies == 0:
        return capped_width_cover(cap, den, box)
    return padded_width_cover(copies, cap, den, box)


def cover_with(which, box, depth):
    """Returns (ok, nodes, leaves): the coverWith recursion with node counts."""
    if accept(which, box):
        return True, 1, 1
    if depth == 0:
        return False, 1, 0
    i = widest(box)
    okl, nl, ll = cover_with(which, left(box, i), depth - 1)
    okr, nr, lr = cover_with(which, right(box, i), depth - 1)
    return okl and okr, 1 + nl + nr, ll + lr


def root_tuples(a):
    ts = []
    for b in range(a, 27):
        for c in range(b, 27):
            for d in range(c, 27):
                for e in range(d, 27):
                    ts.append((a, b, c, d, e))
    return ts


def all_tuples():
    ts = []
    for a in range(1, 27):
        ts.extend(root_tuples(a))
    return ts
