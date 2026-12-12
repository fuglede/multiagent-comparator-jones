#!/usr/bin/env python3
"""Certify the three-leaf bound in notes/jones-tangle-residues.md.

Coefficients are integers in ascending order. No knot enumeration.
"""


def add(*terms):
    return [sum(p[i] for p in terms if i < len(p))
            for i in range(max(map(len, terms)))]


def mul(*factors):
    out = [1]
    for p in factors:
        product = [0] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(p):
                product[i+j] += a*b
        out = product
    return out


def positive(name, polynomial):
    # Divide by d, which is positive. Substitute
    # d = (29 + 135t)/(500(1+t)), clearing the denominator to degree n.
    assert polynomial[0] == 0
    n = len(polynomial) - 2
    coeff = add(*(mul([a * 500**(n-i)], *([[29, 135]]*i), *([[1, 1]]*(n-i)))
                  for i, a in enumerate(polynomial[1:])))
    assert len(coeff) == n+1 and min(coeff) > 0
    print(f"{name}/d: all {len(coeff)} coefficients strictly positive")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    d = [0, 1]
    r = [1, -1]
    low = [4, -1]
    high = mul([3, -1], [3, -1])
    b = mul([2, -1], add(mul(r, high), d))
    k = add(mul(r, r, low, high, high), mul([-1], b, b), [0, -1])
    positive("K", k)
    positive("(K^2 - 4d B^2)", add(mul(k, k), mul([-4], d, b, b)))


if __name__ == "__main__":
    main()
