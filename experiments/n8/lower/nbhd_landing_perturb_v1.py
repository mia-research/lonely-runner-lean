"""Exact rational perturbations of the readings: does the landing move continuously (E1059)?
Rational readings K_i + e_i with |e_i| <= eps, random signs and sizes (seeded), cascade with exact Fractions.
Cases: (a) family members with a positive-width landing component; (b) the realisable multisets whose landing is an
isolated point (control: the landing should jump). Usage: python3 nbhd_landing_perturb_v1.py"""
import random
from fractions import Fraction as F
from math import floor
from nbhd_landing_v1 import right_end
from low_component_census_v1 import cascade

def cascade_q(Ks):
    t = 1 / (8 * min(abs(K) for K in Ks)); steps = 0
    while True:
        best = None
        for K in Ks:
            K = abs(K); x = K * t; j = floor(x + F(1, 2))
            if abs(x - j) < F(1, 8):
                e = (j + F(1, 8)) / K
                if best is None or e > best: best = e
        if best is None: return t
        t = best; steps += 1
        if steps > 10000: return None

random.seed(20261212)
cases = {"family positive width": [(1, 1, 2, 8, 8, 16, 16), (1, 1, 3, 4, 4, 8, 8), (1, 1, 2, 8, 8, 16, 24)],
         "isolated landing (control)": [(1, 2, 3, 4, 5, 6, 7), (1, 1, 2, 2, 3, 3, 7), (1, 1, 2, 2, 3, 4, 15)]}
for name, lst in cases.items():
    print(name)
    for Ks in lst:
        a, b, _ = cascade(Ks); L = F(a, b); R = right_end(Ks, L)
        for eps in (F(1, 10**3), F(1, 10**6)):
            moves = []
            for _ in range(200):
                Kp = [K + F(random.randint(-1000, 1000), 1000) * eps for K in Ks]
                Lp = cascade_q(Kp); moves.append(abs(Lp - L))
            print(f"  {Ks}: L={L}, width {R - L}; eps={eps}: max |L'-L| over 200 = {float(max(moves)):.3e}")
