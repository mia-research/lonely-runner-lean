from fractions import Fraction as F
from order5_c_domains_v1 import dom
def fr(q):
    q = F(q)
    return "%d" % q.numerator if q.denominator == 1 else "%d / %d" % (q.numerator, q.denominator)
out = []
for nm in ["N4_8", "N8_13", "N13_20", "N20_30", "N30_40"]:
    b0, b1 = map(F, nm[1:].split('_'))
    g1 = b0 / (b0 + 5); g2 = 3 * b0 / (3 * b0 - 10)
    Xs = (1 / b0 + 1 / b1) / 2; bs = 1 / Xs
    cons = dom(nm)
    (f7, _), (f8, _) = cons[6], cons[7]
    # form (c0, cx, cy, cz) <= 0  ->  cx x + cy y <= -c0
    p7, q7, r7 = f7[1], f7[2], -f7[0]
    p8, q8, r8 = f8[1], f8[2], -f8[0]
    out.append(f"""theorem band{nm[1:]} {{b c : ℝ}} (hb0 : {fr(b0)} ≤ b) (hb1 : b ≤ {fr(b1)}) (h1 : b < (c - b) * (b + 5))
    (h2 : (c - b) * (3 * b - 10) < 3 * b) :
    ({p7}) * b⁻¹ + ({q7}) * c⁻¹ ≤ {r7} ∧ ({p8}) * b⁻¹ + ({q8}) * c⁻¹ ≤ {r8} := by
  have hg1 : b + {fr(g1)} ≤ c := by nlinarith
  have hg2 : c ≤ b + {fr(g2)} := by nlinarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  constructor
  · apply recip_lin hb hc; nlinarith [mul_nonneg (sub_nonneg.2 hg1) hb.le, sq_nonneg (b - {fr(bs)})]
  · apply recip_lin hb hc
    nlinarith [mul_nonneg (sub_nonneg.2 hg2) hb.le, mul_nonneg (sub_nonneg.2 hb0) (sub_nonneg.2 hb1)]
""")
open("order5_c_band_v1.lean.part", "w").write("\n".join(out))
print("\n".join(out))
