#!/usr/bin/env python3
"""Check the exact constants and examples in notes/jones-conway-splice.md."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path
from runpy import run_path

raw = run_path(str(Path(__file__).with_name("tangle-second-order.py")))
shift, reciprocal, measure = (raw[name] for name in ("shift", "reciprocal", "measure"))


def wheel(q):
    """Coefficient multiplying alpha in (5), after calibrating on S^3."""
    t = len(q)-2
    u, u4 = (sum(F(1, x**p) for x in q) for p in (2, 4))
    return prod(q)**2 * ((t-u)**2 + t-u4) - 2


def vertex(q):
    l = F(prod(x*x-1 for x in q), 576)
    assert l.denominator == 1 and 1152*l == wheel(q)
    return int(l)


def lower(q):
    u = sum(F(1, x*x) for x in q)
    return ((1-u)**2/4 - F(5, 2*prod(q)**2)
            - sum(F(1, 6*x*y) + F(1, 4*x*x*y*y) for x, y in combinations(q, 2)))


def fox_a2(a, b):
    # Alexander polynomial of <x,y | x^a=y^b> from its Fox derivative.
    # Divide (1+t^b+...+t^((a-1)b)) by (1+t+...+t^(a-1)).
    work = [int(i % b == 0) for i in range((a-1)*b + 1)]
    degree = (a-1)*(b-1)
    poly = []
    for i in range(degree+1):
        poly.append(work[i])
        for j in range(i, i+a):
            work[j] -= poly[-1]
    assert not any(work) and poly == poly[::-1] and sum(poly) == 1
    return F(sum((i-degree//2)**2*c for i, c in enumerate(poly)), 2)


def check_prime_family():
    """Compare raw closures with the normalized polynomial of Section 8."""
    mul, add, join = (raw[name] for name in ("mul", "add", "join"))
    mirror = lambda p: {-k: v for k, v in p.items()}
    x = shift(join(reciprocal(-2), reciprocal(3))[::-1], -6)
    beta = add(x[0], mul(raw["DELTA"], x[1]))
    assert beta == {-15: -1} and x[0] == {13: -1, 1: -1, -3: 1}
    # Work in A, so z = -A^4, t = A^(-4).
    u = {12: -1, 16: 1, 28: 1}
    one = {0: 1}
    s2 = {4: -1, 0: -2, -4: -1}
    negate = lambda f: {k: -v for k, v in f.items()}
    for n in (1, 2, 4, 7):
        seen = set()
        for p in range(n+1):
            z, f = raw["ZERO"], one
            for i in range(n):
                z = join(z, x if i < p else tuple(map(mirror, x)))
                f = mul(f, u if i < p else mirror(u))
            a, b = join(z, x[::-1])
            bracket = add(mul(raw["DELTA"], a), b)
            v = mul(bracket, {15*(2*p-n+1): (-1)**(n+1)})
            correction = mul(add(one, s2), mul(add(one, negate(u)), add(one, negate(f))))
            assert mul(s2, v) == add(s2, negate(correction))
            assert all(i % 4 == 0 for i in v)
            t = {-i//4: c for i, c in v.items()}
            assert sum(t.values()) == 1 and sum(i*c for i, c in t.items()) == 0
            signs = {i: (-c if i % 2 else c) for i, c in t.items()}
            assert sum(signs.values()) == 1 and sum(i*c for i, c in signs.items()) == 0
            assert sum(i*(i-1)*c for i, c in signs.items()) == -288*n
            seen.add(tuple(sorted(t.items())))
        assert len(seen) == n+1 and max(t)-min(t) == 7*n+6
        print(f"L={n}: {n+1} distinct polynomials, last span {7*n+6}")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert wheel((2, 3)) == wheel((5, 7)) == 0
    q4 = (2, 3, 5, 7)
    assert sum(map(F, ("-1/2", "1/3", "3/5", "-3/7"))) == F(1, prod(q4))
    left, right = (2, 3, 35), (6, 5, 7)
    a, b = fox_a2(2, 3), fox_a2(5, 7)
    assert (a, b) == (1, 48)
    assert (wheel(q4), wheel(left), wheel(right)) == (194688, 58752, 80640)
    assert (wheel(q4)-wheel(left)-wheel(right))/(a*b) == 1152
    assert wheel(q4)/1152 == vertex(left)+vertex(right)+a*b
    print("wheel normalization: 1/1152, L of (2,3,5,7) =", wheel(q4)/1152)

    # Raw diagram comparison. The caps have slopes -1/6 and 6/35.
    x = reciprocal(-2), reciprocal(3)
    # S(-2 + 1/3) = 3/5 and S(2 + 1/3) = -3/7.
    y = shift(reciprocal(3), -2)[::-1], shift(reciprocal(3), 2)[::-1]
    # S(-6+1/6) = 6/35.
    d2, k = measure(*x, *y)
    dx, kx = measure(*x, shift(reciprocal(6), -6)[::-1])
    dy, ky = measure(*y, reciprocal(-6))
    assert d2 == dx == dy == 1 and k-kx-ky == 288*a*b
    print(f"splice: {k} = {kx} + {ky} + {k-kx-ky}")

    assert lower((3, 4, 5)) > F(1, 12) and lower((2, 5, 7)) > F(1, 16)
    assert F(11, 36) < F(8, 25) == F(288*vertex((2, 3, 5)), 30**2)
    for n in (-4, -2, -1, 0, 1, 2, 5):
        d2, k = measure(*x, shift(reciprocal(-n), -6)[::-1])
        l = vertex((2, 3, abs(6*n+1)))
        assert (d2, k, 2*l) == (1, 132*n*n+84*n, 3*n*n+n)
        assert k-48*l == 60*n*(n+1) and k <= 288*l
        print(f"n={n}: kappa={k}, L={l}")
    check_prime_family()


if __name__ == "__main__":
    main()
