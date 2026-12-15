#!/usr/bin/env python3
"""Small exact checks of the cycle space proof in notes/jones-cycle-directions.md."""
from fractions import Fraction
from math import prod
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
    print(f"Verified specialization, subdivision (signed limit {leading}) and weight two.")


if __name__ == "__main__":
    self_test()
