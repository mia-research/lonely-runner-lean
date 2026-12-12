"""The note's nine-move slice, re-derived exactly on the whole interval 5 < e <= 51/10.
Readings 1, 2, 3, 4, e. Each state R is A or A/e; each phase qR is then a constant, A*e or A/e, so it is
monotone in e, and its range over (5, 51/10] is the interval between its value at e = 51/10 (attained) and its
limit at e = 5 (not attained). A reading is in the way throughout iff that range lies in some open zone
(6l-1, 6l+1), where the limit may sit on the zone's edge; it is clear throughout iff the range lies in a closed
band [6k+1, 6k+5]. Every reading at every state must be one or the other, and the in-the-way set must be a
single reading, whose exit (6l+1)/q is the next state."""
from fractions import Fraction as F
import math
E0, E1 = F(5), F(51, 10)            # range (E0, E1]
# a value of the form c * e^p, p in {-1, 0, 1}
def val(c, p, e): return c * e ** p
def rng(c, p):
    a, b = val(c, p, E0), val(c, p, E1)   # a: limit (open end), b: attained
    return a, b
def status(c, p):
    a, b = rng(c, p)
    lo, hi = min(a, b), max(a, b)
    if p == 0: a = b
    # in the way: open zone, the limit a may touch the edge only if it is not attained
    for l in range(0, 10):
        z0, z1 = 6 * l - 1, 6 * l + 1
        ok_b = z0 < b < z1
        ok_a = (z0 < a < z1) if p == 0 else (z0 <= a <= z1)
        if ok_b and ok_a: return ('way', l)
    for k in range(0, 10):
        if 6 * k + 1 <= lo and hi <= 6 * k + 5: return ('clear', k)
    return ('mixed', (a, b))
names = ['1', 'b', 'c', 'd', 'e']
readings = [(F(1), 0), (F(2), 0), (F(3), 0), (F(4), 0), (F(1), 1)]   # q = c e^p
state = (F(1), 0)    # R = 1
word = []; ok = True
for step in range(20):
    sts = [status(qc * state[0], qp + state[1]) for qc, qp in readings]
    way = [(names[i], s[1], readings[i]) for i, s in enumerate(sts) if s[0] == 'way']
    mixed = [names[i] for i, s in enumerate(sts) if s[0] == 'mixed']
    Rs = "%s%s" % (state[0], "" if state[1] == 0 else "/e")
    print("R = %-6s statuses %s" % (Rs, [(names[i], s[0], s[1] if s[0] != 'mixed' else None) for i, s in enumerate(sts)]))
    if mixed: print("  MIXED:", mixed); ok = False; break
    if not way: print("fixed at R =", Rs); break
    if len(way) > 1: print("  more than one reading in the way:", way); ok = False; break
    nm, l, (qc, qp) = way[0]; word.append(nm)
    state = (F(6 * l + 1) / qc, -qp)          # exit (6l+1)/q
print("word:", word, "| re-derived on the whole interval:", ok and len(word) == 9)
