#!/usr/bin/env python3
"""Checks for notes/jones-three-odd-components.md and notes/jones-odd-tree.md.

Use Mobius inversion on ALL vertex partitions of a few fixed graphs.
Each group of signed edges has one indeterminate rate. No twist lengths
are sampled in the symbolic checks. The graph examples use integer rates.
"""

from collections import Counter
from math import comb, factorial


def partitions(n, prefix=(), count=0):
    """Restricted growth strings and the Mobius coefficient to one block."""
    if len(prefix) == n:
        yield prefix, (-1)**(count-1)*factorial(count-1)
        return
    for i in range(count+1):
        yield from partitions(n, prefix+(i,), max(i+1, count))


def exponential_sum(n, groups, signed=False):
    """Connected sum for edges exp(h*m)-1, optionally with odd signs.

    For a fixed partition allow all edges inside its blocks. Summing
    includes and excludes multiplies the exponentials on those edges.
    The sum over coarsenings then removes every disconnected subgraph.
    """
    poly = Counter()
    for part, mu in partitions(n):
        exponent = tuple(sum(w for u, v, w in group if part[u] == part[v])
                         for group in groups)
        if signed and sum(exponent) % 2:
            mu = -mu
        poly[exponent] += mu
    return {e: c for e, c in poly.items() if c}


def taylor(poly, degree):
    """Return all coefficients through degree, multiplied by degree!."""
    out = Counter()
    for vector, coeff in poly.items():
        def add(i, remaining, value, powers):
            if i == len(vector):
                out[powers] += value
                return
            x = vector[i]
            for k in range(remaining+1 if x else 1):
                add(i+1, remaining-k, value*comb(remaining, k)*x**k, powers+(k,))
        add(0, degree, coeff, ())
    return {p: c for p, c in out.items() if c}


def cycle(i, j, u, v):
    return [(i, u, 1), (j, u, -1), (i, v, -1), (j, v, 1)]


def check(n, groups, degree, expected):
    got = taylor(exponential_sum(n, groups), degree)
    want = {p: c*factorial(degree) for p, c in expected.items()}
    assert got == want, (groups, got, want)


def check_sixth():
    # A has three parts 0,1,2. B is vertex 3 and C has parts 4,5.
    # x_2=0 with both r_0 and r_1 free, or r_2=0 with x_0,x_1 free.
    r0 = [(0, 3, 1), (2, 3, -1)]
    r1 = [(1, 3, 1), (2, 3, -1)]
    check(6, [r0, r1, cycle(0, 1, 4, 5)], 6,
          {(2, 0, 4): 1, (1, 1, 4): 2, (0, 2, 4): 1})
    check(6, [[(0, 3, 1), (1, 3, -1)], cycle(0, 2, 4, 5), cycle(1, 2, 4, 5)], 6,
          {(2, k, 4-k): comb(4, k) for k in range(5)})
    # A and B have two parts each. Only A sends nonzero entries to C.
    check(6, [[(0, 2, 1), (1, 3, -1)], [(1, 2, 1), (1, 3, -1)],
              [(0, 3, 1), (1, 3, -1)], cycle(0, 1, 4, 5)], 6,
          {(2, 0, 0, 4): 1, (1, 1, 0, 4): 2, (0, 2, 0, 4): 1})


def check_eighth():
    # Three nonempty pairs, counts 4+2+2 or 3+3+2.
    check(8, [cycle(0, 1, 4, 5), cycle(2, 3, 6, 7), cycle(4, 5, 6, 7)], 8, {})
    check(8, [cycle(0, 1, 3, 4), cycle(1, 2, 6, 7), cycle(4, 5, 6, 7)], 8, {})
    # Two nonempty pairs. These choices span all rate vectors on the
    # indicated supports, since each vector sums to zero.
    check(6, [cycle(0, 1, 2, 3), cycle(0, 1, 4, 5)], 8, {(4, 4): -1})
    check(7, [cycle(0, 1, 3, 4), cycle(0, 1, 5, 6), cycle(0, 2, 5, 6)], 8,
          {(4, 0, 4): 1})
    check(8, [cycle(0, 1, 4, 5), cycle(0, 2, 4, 5),
              cycle(0, 1, 6, 7), cycle(0, 3, 6, 7)], 8, {})
    check(8, [cycle(0, 1, 4, 5), cycle(0, 1, 6, 7),
              cycle(0, 2, 6, 7), cycle(0, 3, 6, 7)], 8, {})


def check_examples():
    # Two tetrahedra glued along an edge. Verify the entire Laurent sum
    # -(exp(2h)+exp(-2h)-2)^4 = -exp(-8h)*(exp(2h)-1)^8.
    edges = [(0, 1, 1), (2, 3, 1), (4, 5, 1)]
    edges += [(i, j, 2*w) for i, j, w in cycle(0, 1, 2, 3)+cycle(0, 1, 4, 5)]
    assert exponential_sum(6, [edges], signed=True) == {
        (2*k-8,): (-1)**(k+1)*comb(8, k) for k in range(9)}
    # Replace the second odd edge by a singleton, attached to both
    # ends of the first edge at opposite rates. The order drops to six.
    edges = [(0, 1, 1), (0, 2, 2), (1, 2, -2), (3, 4, 1)]
    edges += [(i, j, 2*w) for i, j, w in cycle(0, 1, 3, 4)]
    poly = exponential_sum(5, [edges], signed=True)
    assert taylor(poly, 6) == {(6,): -64*factorial(6)}


def check_trees():
    def order(n, edges, degree, sign):
        assert len({tuple(sorted((i, j))) for i, j, _ in edges}) == len(edges)
        poly = exponential_sum(n, [edges], signed=True)
        jet = taylor(poly, degree)
        assert set(jet) == {(degree,)} and jet[degree,]*sign > 0, jet

    def fan(i, j, k, u, v):
        # A balanced 3-by-2 matrix on two odd paths, including both paths.
        return ([(i, j, 1), (j, k, 1), (u, v, 1)]
                + [(z, u, w) for z, w in zip((i, j, k), (2, 2, -4))]
                + [(z, v, w) for z, w in zip((i, j, k), (-2, -2, 4))])

    def square(i, j, u, v):
        return [(a, b, 2*w) for a, b, w in cycle(i, j, u, v)]

    # Balanced path. Neither terminal leaf has a two-row attachment.
    order(10, fan(0, 1, 2, 3, 4) + fan(5, 6, 7, 8, 9)
          + square(0, 1, 5, 6), 12, -1)
    # Balanced star with three different attachments.
    star = fan(0, 1, 2, 3, 4) + [(5, 6, 1), (7, 8, 1)]
    order(9, star + square(0, 1, 5, 6) + square(1, 2, 7, 8), 12, 1)
    # Costs 4, 2 and 1. Both sides of the cost-two edge have a margin.
    order(9, star + [(0, 5, 2), (1, 6, -2), (2, 7, -4)], 7, -1)
    # Two cost-two leaves require the same pair on the central component.
    order(7, fan(0, 1, 2, 3, 4) + [(0, 5, 2), (1, 5, -2),
                                  (0, 6, 4), (1, 6, -4)], 8, 1)


if __name__ == "__main__":
    check_sixth()
    check_eighth()
    check_examples()
    check_trees()
    print("Checked 9 symbolic coefficients and 6 signed examples through order 12.")
