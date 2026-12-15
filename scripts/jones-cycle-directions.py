#!/usr/bin/env python3
"""Exact checks for notes/jones-cycle-directions.md and jones-cycle-hyperplane.md."""
from fractions import Fraction
from math import comb, prod
from pathlib import Path
from runpy import run_path

flow = run_path(str(Path(__file__).with_name("jones-seifert-flow.py")))


def rank(rows):
    return len(flow["echelon"](rows)[0])


def check(edges, columns, rates, limit=None):
    """Compare direct spanning sums with the independence expansion at y=2."""
    n = len(edges)
    assert n == len(columns) == len(rates) and all(rates)
    incidence = [(1 << a) ^ (1 << b) for a, b in edges]
    r = rank(incidence)
    assert rank(columns) == n-r
    for v in set(a for edge in edges for a in edge):
        parity = 0
        for edge, col in zip(edges, columns):
            if v in edge:
                parity ^= col
        assert parity == 0
    z = [Fraction(2)**a for a in rates]
    direct = independent = leading = 0
    for mask in range(1 << n):
        absent = [i for i in range(n) if mask >> i & 1]
        present = [i for i in range(n) if not (mask >> i & 1)]
        spans = rank([incidence[i] for i in present]) == r
        free = rank([columns[i] for i in absent]) == len(absent)
        assert free == spans
        if spans:
            direct += prod(z[i] for i in absent)*prod(1-z[i] for i in present)
        if free:
            independent += prod(z[i]/(1-z[i]) for i in absent)
            if all(rates[i] > 0 for i in absent):
                leading += (-1)**len(absent)
    assert direct == independent*prod(1-x for x in z)
    if limit is not None:
        assert leading == limit
    return direct, leading


def cleared(edges, rates):
    """Direct reliability numerator and denominator of I at monomials x^m 2^n."""
    incidence = [(1 << a) ^ (1 << b) for a, b in edges]
    r = rank(incidence)
    assert len(edges) == len(rates)
    # The parity vectors form all but one dimension of the cycle space.
    parity = [sum((pair[j] % 2) << i for i, pair in enumerate(rates)) for j in (0, 1)]
    assert rank(parity) == len(edges)-r-1
    for row in parity:
        boundary = 0
        for i, col in enumerate(incidence):
            if row >> i & 1:
                boundary ^= col
        assert boundary == 0
    numerator = {}
    for mask in range(1 << len(edges)):
        if rank([a for i, a in enumerate(incidence) if mask >> i & 1]) < r:
            continue
        poly = {0: 1}
        for i, (m, n) in enumerate(rates):
            present = (mask >> i) & 1
            scale = (-1 if present else 1)*Fraction(2)**n
            new = poly.copy() if present else {}
            for k, v in poly.items():
                new[k+m] = new.get(k+m, 0)+scale*v
            poly = new
        for k, v in poly.items():
            numerator[k] = numerator.get(k, 0)+v
    return numerator, poly  # the last mask includes every edge


def leading_at(poly, point):
    """Order and leading Taylor coefficient of a Laurent polynomial at 1 or -1."""
    shift = -2*(min(poly)//2)  # multiplying by an even power preserves both
    for j in range(max(poly)+shift+1):
        coeff = sum(v*comb(k+shift, j)*point**(k+shift-j)
                    for k, v in poly.items() if k+shift >= j)
        if coeff:
            return j, coeff
    raise AssertionError("zero polynomial")


def pole_test(edges, rates, residue):
    num, den = cleared(edges, rates)
    assert leading_at(num, 1)[0] > leading_at(den, 1)[0]-2
    j, a = leading_at(num, -1)
    k, b = leading_at(den, -1)
    assert j == k-1 and a == residue*b


def self_test():
    # The first three edges are chords of a star, naming the three cycle bits.
    edges = [(1, 2), (1, 3), (2, 3), (0, 1), (0, 2), (0, 3)]
    columns = [1, 2, 4, 3, 5, 6]
    # Lift each column as an integral vector of bits. Restrict its first bit to zero.
    at_zero = [col & 6 for col in columns]
    shortened, _ = check(edges[1:], at_zero[1:], at_zero[1:])
    assert shortened != 0
    # In the cleared sum at the hyperplane, only sets omitting edge zero survive.
    assert shortened == sum(
        prod(1-2**a if mask >> i & 1 else 2**a for i, a in enumerate(at_zero))
        for mask in range(1 << len(edges))
        if rank([(1 << u) ^ (1 << v) for i, (u, v) in enumerate(edges)
                 if mask >> i & 1]) == 3)

    # Subdivide each edge. Types 1 and 2 span the nonmixed types 1, 2, 3.
    # The rate forms are odd multiples of the lifted columns in each pair.
    split, copies, rates = [], [], []
    for i, ((u, v), col) in enumerate(zip(edges, columns)):
        split.extend([(u, 4+i), (4+i, v)])
        copies.extend([col, col])
        a = -col if col == 3 else col
        rates.extend([a, 3*a if col in (1, 2, 3) else -a])
    value, leading = check(split, copies, rates, -8)
    assert value != 0

    # A coloop among distinct columns, then the weight-two exception.
    triangle = [(0, 1), (1, 2), (2, 0)]
    assert check(triangle, [1]*3, [1, -1, 3], -1)[0] != 0
    assert check([(0, 1)]*2, [1, 1], [1, -1], 0)[0] == 0

    # Both examples cancel the double pole at 1. Check the residue in x+1.
    theta = [(0, 1), (0, 2), (2, 1), (0, 3), (3, 4), (4, 5), (5, 1)]
    pole_test(theta, [(m, 0) for m in (1, -3, -3, 2, 2, 2, 2)], -1)
    # Columns 1, 5, 4, 4, 2, 2, 3, 3 with distinguished vector 4.
    other = [(0, 1), (1, 2), (1, 3), (3, 2), (2, 5), (5, 0), (2, 4), (4, 0)]
    pole_test(other, [(1, 0), (-3, 0), (4, 0), (4, 0),
                      (0, 1), (0, -1), (1, 1), (-1, -1)], Fraction(1, 2))
    print(f"Verified specialization, signed limit {leading}, weight two and both residues.")


if __name__ == "__main__":
    self_test()
