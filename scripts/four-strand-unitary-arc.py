"""Exact signs for the folded trace argument in four-strand-unitary-obstruction.md.

Laurent polynomials in L are exponent-to-coefficient dictionaries.
All computations use integers or fractions. No braid enumeration.
"""

from fractions import Fraction
from math import comb


def add(*terms):
    out = {}
    for term in terms:
        for i, a in term.items():
            out[i] = out.get(i, 0) + a
    return {i: a for i, a in out.items() if a}


def mul(*terms):
    out = {0: 1}
    for term in terms:
        out = add(*({i + j: a * b for j, b in term.items()} for i, a in out.items()))
    return out


def bar(p):
    return {-i: a for i, a in p.items()}


def in_v(p):
    """Express a reciprocal Laurent polynomial in v = -(L + L^-1)."""
    assert p == bar(p)
    out = {0: p.get(0, 0)}
    prev, curr = {0: 2}, {1: -1}
    for k in range(1, max(p) + 1):
        out = add(out, mul({0: p.get(k, 0)}, curr))
        prev, curr = curr, add(mul({1: -1}, curr), mul({0: -1}, prev))
    return out


def discriminant(w, x):
    """Return (s+1)^4 times the normalized discriminant for constant x."""
    s = {2: -1, -2: -1}
    d = add(s, {0: 1})
    base = add(mul(s, s), s, {0: -1})
    # q = exp(i theta/2), L = i q, delta = L^(2w).
    sign = (-1)**((w-1)//2)
    rhs = {1-w: sign, -1-w: -sign}
    z = add(rhs, {w: -2*sign*x}, mul({0: -1}, base))
    n = mul(z, bar(z))
    u = mul(z, z, z, {-2*w: 1})
    return in_v(add(mul(n, n), mul({0: -4}, d, add(u, bar(u))),
                    mul({0: 18}, n, d, d), mul({0: -27}, d, d, d, d)))


def evaluate(p, v):
    return sum(a * v**i for i, a in p.items())


def positive_interval(w, x, end):
    p = discriminant(w, x)
    n = max(p)
    # Coefficients of (1+u)^n p(end*u/(1+u)), including the value at end.
    coeffs = [sum(a * end**i * comb(n-i, k-i) for i, a in p.items() if i <= k)
              for k in range(n+1)]
    assert min(coeffs) > 0
    print(f"w={w}, x={x}, end={end}: all {n+1} coefficients positive")


def parabolic_x(a, v):
    # -sin(a theta/2) for v = 2 sin(theta/2), by the odd sine recurrence.
    prev, curr = -v/2, (v**3 - 3*v)/2
    for _ in range((abs(a)-1)//2):
        prev, curr = curr, (2-v**2)*curr-prev
    return prev if a > 0 else -prev


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all certificate checks execute")
    for w in (1, 3, 5):
        for x in (-1, 1):
            positive_interval(w, x, Fraction(1, 5))
    positive_interval(5, -1, 1)
    endpoint = [evaluate(discriminant(5, Fraction(k, 2)), 1) for k in range(-2, 3)]
    assert endpoint == [2601, 1152, 257, -192, -279]
    print("w=5, v=1, x=-1,-1/2,0,1/2,1:", *endpoint)
    samples = {
        1: {-11: 3, 7: 12, 13: 2},
        3: {-15: 2, -9: 10, 3: 10, 9: 3, 15: 2},
        5: {-13: 6, -7: 10, -1: 8, 5: 10, 11: 3},
    }
    for w, tenths in samples.items():
        possible = {a for a in range(-16, 17) if (a-w) % 6 == 0}
        assert possible == tenths.keys() | {1: {-5, 1}, 3: {-3}, 5: set()}[w]
        for a, k in tenths.items():
            v = Fraction(k, 10)
            assert v**2 < 2
            value = evaluate(discriminant(w, parabolic_x(a, v)), v)
            assert value > 0
        print(f"w={w}: excluded parabolic exponents {sorted(tenths)}")


if __name__ == "__main__":
    main()
