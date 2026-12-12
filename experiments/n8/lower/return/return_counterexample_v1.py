"""Order five, the pre-return bound and the window law: exact counterexamples (Fractions only).

Objects (brief D): readings a = 1 < b < c < d, R = 5t; x in the way at R when R*x mod 5 in (-1, 1);
lap K with R*x in (5K-1, 5K+1); exit (5K+1)/x; cascade from R = 1 to the largest exit among the
readings in the way, until none is.  s_i = distinct setters among moves 1..i.

Checked for each witness, exactly:
  * the full trace: at every visited instant, every reading's R*x, its status (in the way / clear) and
    lap, every in-way exit, the setter (unique largest exit is asserted, so no exit tie);
  * the slowest reading a sets no move (the brief's hypothesis);
  * the landing equals the brute-force first lonely instant in [1, R*] (every candidate left end
    (5j+1)/x) and is lonely;
  * at every return: R_{i-1} against (22/27)(3/2)^{s_{i-1}} (the pre-return bound) and R_i against
    (3/2)^{s_i} (the window law / return lemma).
Then the sup of each failing quantity on the witness's cell is approached by an exact sequence.
"""
from fractions import Fraction as F
import math

N = 5


def status(x, R):
    y = R * x
    k = math.floor(y / N + F(1, 2))
    return abs(y - N * k) < 1, k, y


def lonely(xs, R):
    for x in xs:
        y = R * x
        r = y - N * math.floor(y / N)
        if not (1 <= r <= 4):
            return False
    return True


def first_lonely(xs, cap):
    cands = set()
    for x in xs:
        j = 0
        while F(N * j + 1) / x <= cap:
            if F(N * j + 1) / x >= 1:
                cands.add(F(N * j + 1) / x)
            j += 1
    for R in sorted(cands):
        if lonely(xs, R):
            return R
    return None


def trace(b, c, d, verbose=True):
    named = [("a", F(1)), ("b", b), ("c", c), ("d", d)]
    assert 1 < b < c < d
    R = F(1)
    word, Rs, lines = [], [R], []
    seen, out = [], []
    while True:
        inway = []
        row = []
        for n, x in named:
            w, k, y = status(x, R)
            row.append(f"{n}:{y}({'W' if w else 'clear'},lap {k})")
            if w:
                inway.append((F(N * k + 1) / x, n, k))
        lines.append(f"  R_{len(word)} = {R}  " + "  ".join(row))
        if not inway:
            break
        inway.sort(reverse=True)
        assert len(inway) == 1 or inway[0][0] > inway[1][0], "exit tie"
        e, n, k = inway[0]
        assert n != "a", "slowest reading sets a move"
        ret = n in seen
        s_before = len(set(seen))
        word.append((n, k))
        seen.append(n)
        s_after = len(set(seen))
        if ret:
            pre = R / (F(22, 27) * F(3, 2) ** s_before)
            law = e / F(3, 2) ** s_after
            out.append((len(word), n, k, R, s_before, pre, e, law))
        R = e
        Rs.append(R)
    fl = first_lonely([F(1), b, c, d], R)
    assert fl == R and lonely([F(1), b, c, d], R)
    if verbose:
        print(f"readings (1, {b}, {c}, {d})")
        print("  word " + " ".join(f"{n}{k}" for n, k in word))
        for ln in lines:
            print(ln)
        for (i, n, k, Rp, s, pre, e, law) in out:
            sep = "".join(w for w, _ in word[max(j for j in range(i - 1) if word[j][0] == n) + 1:i - 1])
            print(f"  return at move {i}: {n} lap {k}, separator '{sep}', s_(i-1) = {s}, R_(i-1) = {Rp} = {float(Rp):.6f};"
                  f" R_(i-1)/((22/27)(3/2)^s) = {pre} ({'FAILS' if pre >= 1 else 'holds'});"
                  f" R_i = {e}, R_i/(3/2)^s_i = {law} ({'FAILS' if law >= 1 else 'holds'})")
        print(f"  landing R* = {R} = {float(R):.6f} = brute-force first lonely instant: True;"
              f" R* vs 27/8: {'R* > 27/8' if R > F(27, 8) else 'R* < 27/8'}")
    return word, Rs, out


print("== Witness A (cell d2 c1 b1 d5 c2 d6) ==")
trace(F(113, 50), F(337, 100), F(91, 10))
print()
print("== Witness B (cell d2 c1 d3 b1 c2 d6) ==")
trace(F(227, 100), F(341, 100), F(181, 20))
print()

print("== Approach to the cell sups (exact sequences) ==")
print("Cell A: d = 9 + e, c = 4d/11 + e/10, b = (2c/3 + d/4)/2.  Sups: c-return pre-instant 26/9,"
      " d-return pre-instant 121/36, landing 31/9.")
for j in range(2, 8):
    e = F(1, 10 ** j)
    d = 9 + e
    c = F(4, 11) * d + e / 10
    b = (F(2, 3) * c + d / 4) / 2
    word, Rs, out = trace(b, c, d, verbose=False)
    w = "".join(f"{n}{k}" for n, k in word)
    assert w == "d2c1b1d5c2d6", w
    assert Rs[4] == 26 / d and Rs[5] == 11 / c and Rs[6] == 31 / d
    assert F(11, 4) < Rs[4] < F(26, 9) and F(11, 4) < Rs[5] < F(121, 36) and F(27, 8) < Rs[6] < F(31, 9)
    print(f"  e=1e-{j}: word {w}; R_4 = 26/d, 26/9 - R_4 = {float(F(26, 9) - Rs[4]):.3e};"
          f" R_5 = 11/c, 121/36 - R_5 = {float(F(121, 36) - Rs[5]):.3e}; 31/9 - R* = {float(F(31, 9) - Rs[6]):.3e}")
print("Cell B: d = 9 + e, c = 3d/8 + e/10, b = (d/4 + 2c/3)/2.  Sups: d-return pre-instant 88/27, landing 31/9.")
for j in range(2, 8):
    e = F(1, 10 ** j)
    d = 9 + e
    c = F(3, 8) * d + e / 10
    b = (d / 4 + F(2, 3) * c) / 2
    word, Rs, out = trace(b, c, d, verbose=False)
    w = "".join(f"{n}{k}" for n, k in word)
    assert w == "d2c1d3b1c2d6", w
    assert Rs[5] == 11 / c and Rs[6] == 31 / d
    assert F(11, 4) < Rs[5] < F(88, 27) and F(27, 8) < Rs[6] < F(31, 9)
    print(f"  e=1e-{j}: word {w}; R_5 = 11/c, 88/27 - R_5 = {float(F(88, 27) - Rs[5]):.3e}; 31/9 - R* = {float(F(31, 9) - Rs[6]):.3e}")
print("Each approach row asserts exactly: 11/4 < pre-return instant < its sup, and 27/8 < R* < 31/9.")
print("All asserts passed (exact).")
