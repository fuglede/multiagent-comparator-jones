#!/usr/bin/env python3
"""Check examples in notes/jones-arborescent-curvature.md from raw brackets.

Laurent polynomials in A are dictionaries keyed by exponent. All evaluations
use integers or fractions. There is no diagram search.
"""

from fractions import Fraction as F
from math import prod


def add(*terms):
    out = {}
    for p in terms:
        for i, a in p.items():
            out[i] = out.get(i, 0) + a
    return {i: a for i, a in out.items() if a}


def mul(x, y):
    return add(*({i+j: a*b for j, b in y.items()} for i, a in x.items()))


DELTA = {2: -1, -2: -1}
ZERO = ({0: 1}, {})


def join(x, y):
    a, b = x
    c, d = y
    return mul(a, c), add(mul(a, d), mul(b, c), mul(DELTA, mul(b, d)))


def shift(x, n):
    crossing = ({-1: 1}, {1: 1})
    if n < 0:
        crossing = crossing[::-1]
    for _ in range(abs(n)):
        x = join(x, crossing)
    return x


def reciprocal(n):
    # Rotate the integer -n to get slope 1/n.
    return shift(ZERO, -n)[::-1]


def measure(*tangles):
    a, b = ZERO
    for tangle in tangles:
        a, b = join((a, b), tangle)
    bracket = add(mul(DELTA, a), b)
    square = mul(bracket, {-i: c for i, c in bracket.items()})
    assert all(i % 4 == 0 for i in square)
    # A^4 = -exp(i theta). The writhe correction cancels.
    terms = {i//4: (-c if i % 8 else c) for i, c in square.items()}
    return sum(terms.values()), -F(sum(i*i*c for i, c in terms.items()), 2)


def triple(slopes):
    # Each input is (slope, cubic log coefficient, height variance).
    q = prod(t.denominator for t, _, _ in slopes)
    e, ell, w = map(sum, zip(*slopes))
    assert abs(e)*q == 1
    s = sum(F(1, t.denominator**2) for t, _, _ in slopes)
    return (q*q*((1-s)**2/4 - 2*e*ell) - (5-s)/2
            + F(1, 12) - F(1, 12*q*q) - w)


def vertical_data(n):
    return F(1, n), F(n**4 - 5*n*n + 4, 12*n**3), F(n*n-1, 12)


def bridge():
    """Checkerboard state sum. Vertices 0,1 are the boundary poles."""
    edges = [(0, 2), (0, 2), (2, 1), (0, 3), (3, 1), (2, 3)]
    out = [{}, {}]
    for mask in range(1 << len(edges)):
        components = list(range(4))
        for i, (a, b) in enumerate(edges):
            if mask & (1 << i):
                left, right = components[a], components[b]
                components = [left if j == right else j for j in components]
        index = int(components[0] != components[1])
        loops = 2*len(set(components)) - 4 + mask.bit_count() - 1 - index
        assert loops >= 0
        value = {len(edges) - 2*mask.bit_count(): 1}
        for _ in range(loops):
            value = mul(value, DELTA)
        out[index] = add(out[index], value)
    return tuple(out)


def jet(p, residue):
    """Expand p(A) / i^(residue/2) for A = exp((iπ+h)/4)."""
    assert all((i-residue) % 4 == 0 for i in p)
    terms = {i: (-c if (i-residue) % 8 else c) for i, c in p.items()}
    return tuple(sum(c*F(i, 4)**j for i, c in terms.items()) / scale
                 for j, scale in enumerate((1, 1, 2)))


def check(name, tangles, k):
    d2, actual = measure(*tangles)
    assert (d2, actual) == (1, k), (name, d2, actual, k)
    print(f"{name}: D^2 = {d2}, kappa = {actual}")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for ns, k in [((-2, 3, 5), 48), ((-2, 3, 7), 216), ((4, -3, 13), 4440)]:
        assert triple([vertical_data(n) for n in ns]) == k
        check(str(ns), [reciprocal(n) for n in ns], k)

    # -1/2 - 1/5 + 5/7 = 1/70. The last slope is 1 + S(3 + 1/2).
    # Its first character has coefficients 1,2,2,1,1 up to reversal.
    t = shift(shift(reciprocal(2), 3)[::-1], 1)
    ell = -F(2**4 + 7**4 - 5*2**2*7**2 + 3, 12*2*7*7**2)
    weights = [1, 2, 2, 1, 1]
    mean = sum(i*F(w, 7) for i, w in enumerate(weights))
    variance = sum((i-mean)**2*F(w, 7) for i, w in enumerate(weights))
    k = triple([vertical_data(-2), vertical_data(-5), (F(5, 7), ell, variance)])
    check("mixed rational", [reciprocal(-2), reciprocal(-5), t], k)

    # U = -1/2 + 1/3, f(U)=23. After rotation and -6 twists the
    # classical column is horizontal. Rotate once more for vertical.
    u = join(reciprocal(-2), reciprocal(3))
    x = shift(u[::-1], -6)
    y = x[::-1]
    check("rational filling", [u], 0)
    check("two trees", [x, y], 24*24//2)
    check("three trees", [x, x, y], 48*24//2)

    # Normalize the six-crossing bridge and check the filling quadratic.
    b = bridge()
    assert jet(b[0], 0) == (13, -11, F(27, 2))
    assert jet(b[1], 2) == (11, F(11, 2), F(67, 8))
    for k in (1, -5, 2):
        b = shift(b[::-1], k)
    assert jet(b[0], 0) == (-1, -21, F(15, 2))
    assert jet(b[1], 2) == (0, -48, -48)
    for n in (-1, 0, 1):
        check(f"bridge n={n}", [b, reciprocal(n)], 360+1920*n+2256*n*n)
    check("two bridges", [b, b[::-1]], 360+360+2*48**2)


if __name__ == "__main__":
    main()
