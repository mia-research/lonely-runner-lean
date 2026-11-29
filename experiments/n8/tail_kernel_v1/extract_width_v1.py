"""Certificate extractor for the four width checks (E984).

Walks the same coverWith recursion the checks run, emitting, for every root
tuple in rootTuples order, a code the Lean checker `checkWCode` verifies:

  code even  -> leaf, k = code/2:
      k = 0      padded leaf (padded disjunct fired)
      k = 1      empty leaf  (capped disjunct fired)
      k >= 2     width leaf: cell code = loCode + 1024*hiCode, each 128*src+j
                 (src = face index 0..4, j = lap; low faces box.lo, high faces
                 workBox.hi), window endpoints via src = 5: codes 640 (1 or 7)
                 and 641 (9 or 15) over scale
      leaf code  = 2*k
  code odd   -> split: L = code/2 % 2^24 = bit length of the left child,
                 left = code / 2^25 % 2^L, right = code / 2^25 / 2^L.

Splits follow coverWith's widest/left/right.  The Lean kernel re-checks every
code (Fresh.TailWidthCertCode.checkWCode), so this extractor is untrusted:
any mismatch fails the chunk compile.

Usage: python3 extract_width_v1.py <which> <a> <outdir>
   which in {cap17, cap51, twofast, threefast}
"""

import sys, os, json, time, gc
sys.set_int_max_str_digits(0)  # subtree codes exceed the 4300-digit default
gc.disable()  # the memo dict is acyclic; refcounting suffices, and the
              # cyclic collector's scans over millions of entries dominate

SCALE = 8388608
MAX_TOP = 51 * SCALE

WHICH = {
    "cap17":     (0, 17, 25),
    "cap51":     (0, 51, 64),
    "twofast":   (1, 17, 10),
    "threefast": (2, 17, 6),
}

MAX_LEAVES = int(os.environ.get("MAX_LEAVES", "3600"))
MAX_ROOTS = 1500
MAX_ROOTS_TRIVIAL = 6000
MEMO_CAP = 4_000_000
MEMO = {}


def ns(a, b):
    return a - b if a >= b else 0


class Box:
    __slots__ = ("lo", "hi", "key")

    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi
        self.key = (tuple(lo), tuple(hi))


def root_box(a, b, c, d, e):
    lo = []
    hi = []
    for k in (a, b, c, d, e):
        lo.append(SCALE if (2 * k - 1) * SCALE < SCALE else (2 * k - 1) * SCALE)
        hi.append(MAX_TOP if (2 * k + 1) * SCALE > MAX_TOP else (2 * k + 1) * SCALE)
    return Box(lo, hi)


def widest(box):
    lo, hi = box.lo, box.hi
    k = 0
    for i in range(1, 5):
        if (hi[i] - lo[i]) * lo[k] > (hi[k] - lo[k]) * lo[i]:
            k = i
    return k


def left(box, i):
    m = (box.lo[i] + box.hi[i]) // 2
    return Box(list(box.lo), [m if j == i else box.hi[j] for j in range(5)])


def right(box, i):
    m = (box.lo[i] + box.hi[i]) // 2
    return Box([m if j == i else box.lo[j] for j in range(5)], list(box.hi))


def work_lo_hi(copies, cap, box):
    lo = list(box.lo)
    hi = [min(cap * SCALE, (SCALE if i < copies else box.hi[i])) for i in range(5)]
    return lo, hi


def stream_cells(lo, hi):
    """Cells of the box with named bound codes, in Lean's cells order.

    Cell = (lo.n, lo.d, hi.n, hi.d).  Low bound code 128*i+j names the ratio
    (8j+1)/lo[i]; high bound code 128*i+j names (8j+7)/hi[i]; the initial
    window endpoints carry codes 640/641 (src = 5).
    """
    level = [((1, SCALE, 7, SCALE), 640, 640), ((9, SCALE, 15, SCALE), 641, 641)]
    for i in range(5):
        lo_i, hi_i = lo[i], hi[i]
        nxt = []
        for (ln, ld, hn, hd), nlo, nhi in level:
            start = ns((ln * hi_i) // ld, 7) // 8
            stop = ns((hn * lo_i) // hd, 1) // 8
            for j in range(start, stop + 1):
                wln, wld = 8 * j + 1, lo_i
                whn, whd = 8 * j + 7, hi_i
                if ln * wld <= wln * ld:
                    nlo2, nloN, nloD = 128 * i + j, wln, wld
                else:
                    nlo2, nloN, nloD = nlo, ln, ld
                if hn * whd <= whn * hd:
                    nhi2, nhiN, nhiD = nhi, hn, hd
                else:
                    nhi2, nhiN, nhiD = 128 * i + j, whn, whd
                if nloN * nhiD <= nhiN * nloD:
                    nxt.append(((nloN, nloD, nhiN, nhiD), nlo2, nhi2))
        level = nxt
    return level


def wide_cell(den, ln, ld, hn, hd):
    ds = den * SCALE
    return hd * ld + ds * ln * hd <= ds * hn * ld


def window_check(ln, ld, hn, hd):
    return (ln > 0 and hn > 0 and ld > 0 and hd > 0
            and 1 * ld <= ln * SCALE and ln * SCALE <= hn * ld
            and hn * SCALE <= 15 * hd
            and (hn * SCALE <= 7 * hd or 9 * ld <= ln * SCALE))


def face_check(ln, ld, hn, hd, lo, hi):
    j = ns(ln * lo, ld) // (8 * ld)
    return (8 * j + 1) * ld <= ln * lo and hn * hi <= (8 * j + 7) * hd


def slow_check(c, lo, hi):
    ln, ld, hn, hd = c
    if not window_check(ln, ld, hn, hd):
        return False
    for i in range(5):
        if not face_check(ln, ld, hn, hd, lo[i], hi[i]):
            return False
    return True


def width_witness(copies, cap, den, box):
    """Cell code (nlo + 1024*nhi) of a passing cell, or None."""
    key = box.key
    if key in MEMO:
        return MEMO[key]
    lo, hi = work_lo_hi(copies, cap, box)
    result = None
    for (c, nlo, nhi) in stream_cells(lo, hi):
        ln, ld, hn, hd = c
        if wide_cell(den, ln, ld, hn, hd) and slow_check(c, lo, hi):
            if nlo >= 1024 or nhi >= 1024:
                raise RuntimeError(f"cell code overflow {nlo} {nhi}")
            result = nlo + 1024 * nhi
            break
    if len(MEMO) < MEMO_CAP:
        MEMO[key] = result
    return result


def accept_code(copies, cap, den, box):
    """Leaf code if the box is accepted, else None."""
    if copies > 0:
        for i in range(copies):
            if SCALE < box.lo[i]:
                return 0
    if cap * SCALE < box.lo[4]:
        return 2
    w = width_witness(copies, cap, den, box)
    return None if w is None else 2 * (2 + w)


def emit(copies, cap, den, box, depth, budget=None):
    if budget is not None:
        budget[0] += 1
        if budget[0] > 3_000_000:
            raise RuntimeError("node budget exceeded (model mismatch?)")
    a = accept_code(copies, cap, den, box)
    if a is not None:
        return a
    if depth == 0:
        return None
    i = widest(box)
    l = emit(copies, cap, den, left(box, i), depth - 1, budget)
    if l is None:
        return None
    r = emit(copies, cap, den, right(box, i), depth - 1, budget)
    if r is None:
        return None
    L = l.bit_length()
    if L >= (1 << 24):
        raise RuntimeError("left code too long for the 24-bit length field")
    return 1 + (L << 1) + (l << 25) + (r << (25 + L))


def code_leaves(code):
    """Number of leaves of the tree a code names."""
    if code % 2 == 0:
        return 1
    L = (code >> 1) % (1 << 24)
    left = (code >> 25) % (1 << L)
    right = (code >> 25) >> L
    return code_leaves(left) + code_leaves(right)


CUT_LEAVES = int(os.environ.get("CUT_LEAVES", "3200"))


def cut_root(copies, cap, den, box, path, depth, out):
    """Cut an oversized root tree into subtree files of at most CUT_LEAVES leaves.

    out gathers (path, code) leaf entries; the returned value is a nested
    cut tree: ("leaf",) at emitted subtrees, ("split", l, r) at cut points.
    """
    code = emit(copies, cap, den, box, depth)
    if code is None:
        raise RuntimeError("coverWith failed inside a cut root")
    if code_leaves(code) <= CUT_LEAVES:
        out.append((list(path), code))
        return "leaf"
    if depth == 0:
        raise RuntimeError("cut reached depth 0")
    i = widest(box)
    l = cut_root(copies, cap, den, left(box, i), path + [False], depth - 1, out)
    r = cut_root(copies, cap, den, right(box, i), path + [True], depth - 1, out)
    return ("split", l, r)


def root_tuples(a):
    ts = []
    for b in range(a, 27):
        for c in range(b, 27):
            for d in range(c, 27):
                for e in range(d, 27):
                    ts.append((a, b, c, d, e))
    return ts


def main():
    which, a, outdir = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    copies, cap, den = WHICH[which]
    os.makedirs(outdir, exist_ok=True)
    ts = root_tuples(a)
    codes = []
    t0 = time.time()
    fails = []
    for (A, B, C, D, E) in ts:
        code = emit(copies, cap, den, root_box(A, B, C, D, E), 32)
        if code is None:
            fails.append((A, B, C, D, E))
        codes.append(code)
    dt = time.time() - t0
    # partition into regular chunks and cut entries for oversized roots
    units = []  # ("chunk", start, count) or ("cut", start, roottuple, cuttree, files)
    i = 0
    while i < len(ts):
        if codes[i] is None:
            i += 1
            continue
        lv = code_leaves(codes[i])
        if lv > MAX_LEAVES:
            out = []
            tree = cut_root(copies, cap, den, root_box(*ts[i]), [], 32, out)
            units.append(("cut", i, ts[i], tree, out))
            i += 1
            continue
        j = i
        leaves = 0
        while j < len(ts):
            if codes[j] is None or code_leaves(codes[j]) > MAX_LEAVES:
                break
            leaves += code_leaves(codes[j])
            n_roots = j - i + 1
            all_leaves = leaves == n_roots
            if (all_leaves and n_roots >= MAX_ROOTS_TRIVIAL) or \
               (not all_leaves and (n_roots >= MAX_ROOTS or leaves >= MAX_LEAVES)):
                break
            j += 1
        units.append(("chunk", i, j - i))
        i = j
    prefix = which
    manifest = {
        "which": which, "copies": copies, "cap": cap, "den": den, "a": a,
        "roots": len(ts), "seconds": round(dt, 1), "fails": fails,
        "total_leaves": sum(code_leaves(c) for c in codes if c is not None),
        "cuts": 0,
        "chunks": [],
    }
    chunk_idx = 0
    cut_idx = 0
    for u in units:
        if u[0] == "chunk":
            _, start, count = u
            cs = codes[start:start + count]
            thm = f"{prefix}_s{a:02d}c{chunk_idx:04d}"
            fname = f"S{a:02d}C{chunk_idx:04d}.lean"
            chunk_idx += 1
            body = ", ".join(hex(c) for c in cs)
            with open(os.path.join(outdir, fname), "w") as f:
                f.write("import Fresh.TailWidthCertCode\n\n"
                        "namespace Fresh.TailWidthCert.TailW." + prefix + "\n"
                        "open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert\n"
                        "set_option maxRecDepth 100000\n"
                        "set_option maxHeartbeats 0\n\n"
                        f"theorem {thm} : wChunkOK {copies} {cap} {den} {a} {start} "
                        f"[{body}] = true := by decide +kernel\n\n"
                        f"end Fresh.TailWidthCert.TailW.{prefix}\n")
            manifest["chunks"].append({"start": start, "count": count,
                                       "file": fname, "thm": thm})
        else:
            _, start, t, tree, out = u
            files = []
            for k, (path, code) in enumerate(out):
                thm = f"{prefix}_s{a:02d}r{start:05d}p{k:03d}"
                fname = f"S{a:02d}R{start:05d}P{k:03d}.lean"
                plit = "[" + ", ".join("true" if x else "false" for x in path) + "]"
                with open(os.path.join(outdir, fname), "w") as f:
                    f.write("import Fresh.TailWidthCertCode\n\n"
                            "namespace Fresh.TailWidthCert.TailW." + prefix + "\n"
                            "open Fresh.TailStrip49 Fresh.TailStrip49Cert Fresh.TailWidthCert\n"
                            "set_option maxRecDepth 100000\n"
                            "set_option maxHeartbeats 0\n\n"
                            f"theorem {thm} : checkWCode {copies} {cap} {den} 40 "
                            f"(boxAt (rootOf ({t[0]}, {t[1]}, {t[2]}, {t[3]}, {t[4]})) "
                            f"{plit}) {hex(code)} = true := by decide +kernel\n\n"
                            f"end Fresh.TailWidthCert.TailW.{prefix}\n")
                files.append({"idx": k, "path": path, "code": code,
                              "file": fname, "thm": thm})
            manifest["chunks"].append({"start": start, "count": 1, "kind": "cut",
                                       "root": list(t), "cut": tree, "files": files})
            manifest["cuts"] += 1
            cut_idx += 1
    with open(os.path.join(outdir, f"manifest_{which}_{a:02d}.json"), "w") as f:
        json.dump(manifest, f)
    print(f"{which} slice {a}: {len(ts)} roots, {manifest['total_leaves']} leaves, "
          f"{len(fails)} fails, {chunk_idx} chunks, {cut_idx} cuts, {dt:.1f}s", flush=True)


if __name__ == "__main__":
    main()
