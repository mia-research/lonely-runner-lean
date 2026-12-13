"""Order six: exact landing word at the largest lap count of order6_lap_search_v1 (start 121), on its
readings as printed there (five decimals), as exact rationals.  Prints each move's setter and lap l
(setter * R = 6 l + 1 at the exit) and q * R at the landing for every reading."""
from fractions import Fraction as F
r = [F(1), F("2.38829"), F("2.89478"), F("3.79955"), F("5.00003")]
R = F(1); w = []
while True:
    bl = [((6 * round(x * R / 6) + 1) / x, x, round(x * R / 6)) for x in r if abs(x * R - 6 * round(x * R / 6)) < 1]
    if not bl: break
    ex, x, l = max(bl); w.append((str(x), l)); R = ex
print("readings", [str(x) for x in r])
print("landing R =", R, "=", float(R), " laps", float(R / 6), " moves", len(w))
print("setters (reading, lap):", w)
print("q*R at landing:", [(str(x), str(x * R), float(x * R)) for x in r])
