"""Order 5: the long words are a cluster walking its lap windows (exact).

Readings 1, b, c = b q, d = b q^2 with q slightly above 1 (three fast readings bunched by a common
ratio). At lap k the in-way windows ((5k-1)/x, (5k+1)/x) of d, c, b overlap in a chain when
q < (5k+1)/(5k-1), and the chain hands over to lap k+1 when q^2 > (5k+4)/(5k+1). The number of laps
satisfying both is about the width of a band in k, so it grows as the readings grow. This script
runs the exact cascade on such triples and prints the word, its length and the landing, and checks
the landing is the first lonely instant (brute force). Exact Fractions.
"""
from fractions import Fraction as F
from order5_word_map_v1 import in_way, first_lonely_R

N = 5


def cascade(named):
    """The cascade of order5_word_map_v1.py without its 30-move safety stop."""
    R = F(1)
    word = []
    while True:
        best = None
        for name, x in named:
            w, k = in_way(x, R)
            if w:
                e = F(N * k + 1) / x
                if best is None or e > best[0] or (e == best[0] and x > best[3]):
                    best = (e, name, k, x)
        if best is None:
            return R, word
        R = best[0]
        word.append((best[1], best[2]))


def band(q, kmax=2000):
    """Laps k at which the dcb chain conditions hold for c = bq, d = bq^2:
    q < (5k+1)/(5k-1) and q^2 > (5k+4)/(5k+1)."""
    ks = [k for k in range(1, kmax) if q < F(5 * k + 1, 5 * k - 1) and q * q > F(5 * k + 4, 5 * k + 1)]
    return (ks[0], ks[-1]) if ks else None


def run(b, q):
    c, d = b * q, b * q * q
    R, word = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
    ok = first_lonely_R([F(1), b, c, d], R) == R
    laps = [k for x, k in word]
    s = "".join(x for x, k in word)
    print(f"b={b} q={q} (dcb band of laps {band(q)}): word {s} (length {len(s)}), laps {laps[0]}..{laps[-1] if laps else '-'}, "
          f"R*={R} ~{float(R):.5f}, first lonely: {ok}")
    return len(s)


def chain_conditions(b, c, d, laps):
    """For the word dcb repeated over laps k..: d->c and c->b hand over inside lap k when
    d/c < (5k+1)/(5k-1) and c/b < (5k+1)/(5k-1); b hands over to d at lap k+1 when
    d/b > (5k+4)/(5k+1); the chain ends at d's exit at lap K when c's lap-K window starts at or after
    it, d/c >= (5K+1)/(5K-1), and b's lap-K window too, d/b >= (5K+1)/(5K-1)."""
    out = []
    for k in laps[:-1]:
        r = F(5 * k + 1, 5 * k - 1)
        out.append(d / c < r and c / b < r and d / b > F(5 * k + 4, 5 * k + 1))
    K = laps[-1]
    rK = F(5 * K + 1, 5 * K - 1)
    out.append(d / c >= rK and d / b >= rK)
    return out


def main():
    print("the three dcbdcbd triples of order5_grammar_v1 (laps 4, 5, then d at lap 6):")
    for b, c, d in ((F(152, 9), F(18), F(872, 45)), (F(1151, 68), F(8635, 476), F(9349, 476)),
                    (F(87, 5), F(3133, 170), F(77839, 3910))):
        R, word = cascade([("a", F(1)), ("b", b), ("c", c), ("d", d)])
        print(f"  b={b} c={c} d={d}: word {''.join(x for x, k in word)}, "
              f"conditions at laps 4, 5 and end at 6: {chain_conditions(b, c, d, [4, 5, 6])}")
    q = F(2031, 2000)
    for b in (F(97), F(197), F(397), F(797)):
        run(b, q)
    print("ratio closer to 1, larger readings:")
    q = F(20031, 20000)
    for b in (F(997), F(1997), F(3997)):
        run(b, q)


if __name__ == "__main__":
    main()
