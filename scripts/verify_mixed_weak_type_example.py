"""Floating-point checks of the example of the paper.  Nothing here is part of a proof.

The weight equals 4^k/(18 pi) on the rectangles [a_k, a_k + 18 pi 8^-k] x (2^-(k+1), 2^-k], 5 <= k, and 1 elsewhere.
Areas of intersections with tents are computed exactly; the operators are computed by Gauss quadrature.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np

rng = np.random.default_rng(20261222)
PI = math.pi
KMAX = 40
checks, values = {}, {}


def tower(k):
    m = 0
    while 4 ** (m + 1) <= k:
        m += 1
    return float(m)


def average(positions, left, length):
    """Average of the weight over [left, left+length] x (0, length]."""
    total = length ** 2
    for k, a in positions.items():
        width = min(left + length, a + 18 * PI * 8.0 ** -k) - max(left, a)
        high = min(length, 2.0 ** -k) - 2.0 ** -(k + 1)
        if width > 0 and high > 0:
            total += (4.0 ** k / (18 * PI) - 1) * width * high
    return total / length ** 2


def largest_average(positions):
    best = 0.0
    a = np.array(list(positions.values()))
    for k in range(3, 20):
        for length in 2.0 ** -(k + 1) * np.array([1.001, 1.05, 1.2, 1.5, 1.9, 2.0, 2.5]):
            for left in np.concatenate([a, a - length * rng.random(len(a))]):
                best = max(best, average(positions, left, length))
    for _ in range(4000):
        length = 10 ** rng.uniform(-6, 1.3)
        best = max(best, average(positions, rng.choice(a) - length * rng.random(), length))
    return best


# averages over tents
levels = range(5, KMAX)
for name, pos in {"one tower": {k: 0.0 for k in levels}, "several towers": {k: tower(k) for k in levels},
                  "random positions": {k: float(rng.uniform(-0.05, 0.05)) for k in levels}}.items():
    values[f"largest average, {name}"] = largest_average(pos)
    checks[f"averages at most 11/3, {name}"] = values[f"largest average, {name}"] <= 11 / 3

# the rectangles
checks["mass of the square of the weight on a rectangle is 1/(36 pi)"] = all(
    math.isclose((4.0 ** k / (18 * PI)) ** 2 * (18 * PI * 8.0 ** -k) * 2.0 ** -(k + 1), 1 / (36 * PI), rel_tol=1e-12)
    for k in levels)
checks["width at most 2^-k/16"] = all(18 * PI * 8.0 ** -k <= 2.0 ** -k / 16 for k in levels)

# the operators applied to the normalised indicator function of the test rectangle
x, wt = np.polynomial.legendre.leggauss(16)
x, wt = (x + 1) / 2, wt / 2
low_pos, low_re, dom = math.inf, math.inf, True
for N in range(6, 26):
    r = 2.0 ** -N
    xi, eta = np.meshgrid(-r / 8 + x * r / 8, r / 2 + x * r / 2)
    W = np.outer(wt, wt)
    for k in range(5, N):
        q = 2.0 ** -k
        for s in (0, .5, 1):
            for t in (0, .5, 1):
                z = s * 18 * PI * 8.0 ** -k + 1j * (q / 2 + t * q / 2)
                ker = (z - (xi - 1j * eta)) ** -2.0
                p = -(W * ker).sum() / PI
                pplus = (W * abs(ker)).sum() / PI
                c = 18 * PI / 4.0 ** k
                low_pos, low_re = min(low_pos, c * pplus), min(low_re, c * p.real)
                dom &= abs(p) <= pplus * (1 + 1e-12)
values["smallest value of P+(fv)/v on the rectangles"] = low_pos
values["smallest value of Re P(fv)/v on the rectangles"] = low_re
checks["P+(fv)/v exceeds 6"] = low_pos > 6
checks["Re P(fv)/v exceeds 6"] = low_re > 6
checks["|P| at most P+"] = bool(dom)

# the kernel bound at random points
ok = True
for _ in range(200000 // 20):
    k = int(rng.integers(5, 15))
    N = int(rng.integers(k + 1, 20))
    q, r = 2.0 ** -k, 2.0 ** -N
    z = rng.random(20) * 18 * PI * 8.0 ** -k + 1j * q * (1 + rng.random(20)) / 2
    w = -rng.random(20) * r / 8 + 1j * r * (1 + rng.random(20)) / 2
    ok &= bool(((-(z - w.conj()) ** -2.0).real >= 0.36 * 4.0 ** k).all())
checks["Re of the kernel at least 0.36 4^k"] = ok

# the rectangles in the disc: zeta = (z - i)/(z + i) has |d zeta/dz|^2 = 4/|z + i|^4
square, first = [], []
for k in range(5, 26):
    h = 4.0 ** k / (18 * PI)
    q = 2.0 ** -k
    X, Y = np.meshgrid(x * 18 * PI * 8.0 ** -k, q / 2 + x * q / 2)
    Z = X + 1j * Y
    step = 1e-6
    slope = abs(((Z + step - 1j) / (Z + step + 1j) - (Z - 1j) / (Z + 1j)) / step) ** 2
    area = (np.outer(wt, wt) * slope).sum() * 18 * PI * 8.0 ** -k * q / 2
    square.append(h ** 2 * area)
    first.append(h * area * 4.0 ** k)
values["smallest mass of a rectangle in the disc, square of the weight"] = min(square)
values["largest mass of a rectangle in the disc, square of the weight"] = max(square)
values["largest mass of a rectangle in the disc times 4^k, weight"] = max(first)
checks["masses in the disc lie between 1/(12 pi) and 1/(9 pi)"] = 1 / (12 * PI) <= min(square) and max(square) <= 1 / (9 * PI) * (1 + 1e-5)
checks["mass of the weight in the disc at most 2 4^-k"] = max(first) <= 2 * (1 + 1e-5)

out = {"checks": {k: bool(v) for k, v in checks.items()}, "values": {k: round(float(v), 6) for k, v in values.items()}}
out["all"] = all(out["checks"].values())
Path(__file__).with_name("mixed_weak_type_example_verification.json").write_text(json.dumps(out, indent=1) + "\n")
print(json.dumps(out, indent=1))
sys.exit(0 if out["all"] else 1)
