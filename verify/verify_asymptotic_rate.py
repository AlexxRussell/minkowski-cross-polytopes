"""Exact rational verification of the 24-direction asymptotic upper bound (< 0.694606).
Runs identically under python3 -B and python3 -B -O (zero bare assert statements).
"""
import os
from fractions import Fraction as F
from math import comb, isqrt

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def log_bounds(z):
    require(z > 0, "log argument must be positive")
    a = z.numerator.bit_length() - z.denominator.bit_length()
    if z < F(2) ** a:
        a -= 1
    y = z / F(2) ** a
    require(1 <= y <= 2, "range reduction failed")
    def series(x):
        t = (x - 1) / (x + 1)
        g = 2 * sum(t ** j / j for j in range(1, 38, 2))
        require(0 <= t <= F(1, 3), "artanh argument out of range")
        return g
    v = a * series(F(2)) + series(y)
    err = (1 + abs(a)) * F(3, 3 ** 39)
    return v - err, v + err

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        if v:
            for j, w in enumerate(b):
                c[i + j] += v * w
    return c

def bound(rows, degree):
    B = 10 ** 11
    A = 10 ** 10
    R = [[round(c * isqrt((2 * j + 1) * 10 ** 40) * B / 10 ** 20 * (1 - F(1, 10 ** 8)))
          for j, c in enumerate(row[1:], 1)] for row in rows]
    L = len(R[0]) if R else 0
    require(all(len(row) == L for row in R), "inconsistent row length")
    G = [[sum(F(x * y, 2 * j + 1) for j, (x, y) in enumerate(zip(row, r), 1)) for r in R] for row in R]
    require(all(sum(map(abs, g)) <= B ** 2 for g in G), "Gram norm exceeds I")
    W = []
    for j in range(1, L + 1):
        t = 0
        w = []
        for k in range(j + 1):
            c = (-1) ** (j - k) * comb(j, k) * comb(j + k, k)
            require(c % (k + 1) == 0, "Legendre integral divisibility failed")
            t -= c // (k + 1)
            if k < j:
                w.append(t)
        require(t == 0, "Legendre boundary zero failed")
        W.append(w)
    P = [0] * (2 * L + 1)
    last = F(1)
    total = log_bounds(F(2))[1] - 1
    for row, rr in zip(rows, R):
        sig = round(row[0] * A)
        s = F(sig, A)
        require(0 < s <= last, "s_j not positive nonincreasing")
        last = s
        r = (F(A * 10 ** 15, isqrt((A ** 2 - sig ** 2) * 10 ** 30)) - 1) / 2
        require((1 + 2 * r) ** 2 * (1 - s * s) >= 1 and r > 0, "r_j enclosure failed")
        total += log_bounds(1 + r)[1] + r * log_bounds(1 + 1 / r)[1]
        V = [0] * L
        for c, w in zip(rr, W):
            for i, u in enumerate(w):
                V[i] += c * u
        for i, v in enumerate(mul(V, V)):
            P[i + 1] += sig * v
            P[i + 2] -= sig * v
    prod = [1]
    for k in range(1, degree + 1):
        prod = mul(prod, P)
        integ = sum(F(v, i + 1) for i, v in enumerate(prod)) / (A * B ** 2) ** k
        require(0 <= integ <= F(1, 2) ** k, "Taylor moment out of bounds")
        total -= integ / k
    return total

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "rate_parameters.txt")) as f:
        rows = [list(map(F, line.split())) for line in f if line.strip()]
    require(len(rows) == 24 and all(len(row) == 25 for row in rows), "expected 24x25 parameter matrix")
    for j, a, b in [(0, "0.735", "0.736"), (1, "0.69", "0.70"), (24, "0.694605", "0.694606")]:
        x = bound(rows[:j], 12)
        margin = log_bounds(F(b))[0] - x
        print(f"directions={j:2d} upper={b} log_margin={float(margin):.12e}")
        require(margin > 0 and x > log_bounds(F(a))[1], f"bracket check failed at j={j}")
    # Negative control: tightening target to 0.694605 must fail
    x24 = bound(rows, 12)
    require(log_bounds(F("0.694605"))[0] - x24 < 0, "negative control failed")
    print("PASS: exact rational 24-direction bound < 0.694606 verified (negative control 0.694605 rejected).")

if __name__ == "__main__":
    main()
