import sys, json
from fractions import Fraction as F
from order5_c_gen_v1 import *

def lin(cx, cy, cz, c0, strict=False):
    den = math.lcm(*[F(v).denominator for v in (cx, cy, cz, c0)])
    return (tuple(int(F(v) * den) for v in (c0, cx, cy, cz)), strict)

def dom(name):
    if name == 'B':   # 1 <= b <= 8/3, 2b <= c <= 12, c <= d <= 2c
        return [lin(1, 0, 0, -1), lin(-8, 0, 0, 3), lin(-1, 2, 0, 0), lin(0, -12, 0, 1), lin(0, -1, 1, 0), lin(0, 1, -2, 0)]
    if name == 'L':   # 1 <= b <= 4, b <= c <= 2b, c <= d <= 2c
        return [lin(1, 0, 0, -1), lin(-4, 0, 0, 1), lin(-1, 1, 0, 0), lin(1, -2, 0, 0), lin(0, -1, 1, 0), lin(0, 1, -2, 0)]
    if name.startswith('N'):  # band slab
        b0, b1 = map(F, name[1:].split('_'))
        g1 = b0 / (b0 + 5); g2 = 3 * b0 / (3 * b0 - 10)
        cons = [lin(b0, 0, 0, -1), lin(-b1, 0, 0, 1), lin(-1, 1, 0, 0), lin(1, -2, 0, 0), lin(0, -1, 1, 0), lin(0, 1, -2, 0)]
        Xs = (1 / b0 + 1 / b1) / 2
        fXs = Xs / (1 + g1 * Xs); fp = 1 / (1 + g1 * Xs) ** 2
        cons.append(lin(-fp, 1, 0, -(fXs - fp * Xs)))          # y <= tangent
        Xa, Xb = 1 / b1, 1 / b0
        ha, hb = Xa / (1 + g2 * Xa), Xb / (1 + g2 * Xb)
        sl = (hb - ha) / (Xb - Xa)
        cons.append(lin(sl, -1, 0, ha - sl * Xa))              # y >= chord
        return cons
    raise ValueError(name)

if __name__ == "__main__":
    name = sys.argv[1]
    cons = dom(name)
    st = Stats()
    tree = build_state(cons, 1, 0, "", st)
    info = dict(domain=name, cons=[[list(f), s] for f, s in cons], states=st.states, leaves=st.leaves,
                splits=st.splits, words=len(st.words), maxlen=st.maxlen, maxR=st.maxR, fails=st.fail[:5])
    print(json.dumps(info))
    json.dump(dict(info=info, words=st.words, tree=tree), open("tree_%s.json" % name, "w"))
    if st.fail:
        sys.exit(1)
    out = []; ctr = [0]
    emit(tree, out, 2, ctr)
    hyps = " ".join("(d%d : %s)" % (i + 1, tostr(f, s)) for i, (f, s) in enumerate(cons))
    thm = "tree%s" % name.replace('.', '_')
    hdr = ["set_option maxHeartbeats 0 in",
           "/-- Actual-cascade tree on domain %s. -/" % name,
           "theorem %s (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)" % thm,
           "    %s :" % hyps,
           "    Lands x y z 1 := by"]
    open("tree_%s.lean.part" % name, "w").write("\n".join(hdr + out) + "\n")
