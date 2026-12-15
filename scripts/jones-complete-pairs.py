#!/usr/bin/env python3
"""Complete graphs on pairs with independent outside positives.

See notes/jones-complete-pairs.md. For diagrams use jones-sparse-cycles.py.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path


def core_terms(x, neighbors):
    """Right sides of (2) and (3), also used with different moments on trees."""
    n = len(x)
    assert n >= 3 and len(neighbors) == n
    fourth = 6*comb(n+1, 4)-2*(sum(j**3 for j in x)-comb(n, 2)**2)
    fifth = -sum(j**3*(j-1) for j in x)-10*comb(n, 3)-12*comb(n, 4)
    lengths = {}
    for i, j in combinations(range(n), 2):
        a = len(neighbors[i] & neighbors[j])
        assert a == 0 or a % 2 == 1
        lengths[i, j] = a
        Q = 3*(a*a-1)//4 if a else 0
        fourth += Q
        fifth += (2*x[i]+2*x[j]-3*n+4-a)*Q
    for i, j, k in combinations(range(n), 3):
        triple = len(neighbors[i] & neighbors[j] & neighbors[k])
        b = lengths[i, j]+lengths[i, k]+lengths[j, k]-2*triple
        assert b % 2 and b >= max(1, triple)
        fourth += 3*(b-1)
        fifth += (3*(b-1)*(2*(x[i]+x[j]+x[k])-4*n+3)
                  -9*(b*b-1)//4+3*(triple*triple-triple % 2)//2)
    return fourth, fifth


def coefficients(x, neighbors):
    """Equations (2) and (3). neighbors[i] contains outside names seeing pair i."""
    n = len(x)
    assert sum(x) == comb(n, 2) and sum(j*(j-1) for j in x) == 2*comb(n, 3)
    fourth, fifth = core_terms(x, neighbors)
    # Clear the denominator in (7).
    assert 960*fifth <= (-28*sum(j**4 for j in x)
                         -n*(n-1)*(160*(n-2)*(3*n+1)-120*(2*n-1)-87*n*(n-1))) < 0
    assert n > 25 or fourth > 0
    return fourth, fifth


def four_colors():
    rows = Counter()
    for a, b, c, d in product((1, 2, 3), repeat=4):
        colors = (a, b, c, d)
        kind = tuple(sorted(Counter(colors).values(), reverse=True))
        sign = (-1)**sum(i != j for i, j in combinations(colors, 2))
        rows[kind, 0] += sign
        for j, xor in enumerate((a^b, a^b^c, a^b^c^d), 2):
            rows[kind, j] -= sign*(j-bool(xor))
    assert [[rows[kind, j] for j in (0, 2, 3, 4)]
            for kind in sorted({k for k, _ in rows}, reverse=True)] == [
        [3, -6, -6, -12], [-24, 36, 48, 72], [18, -24, -36, -72], [-36, 42, 90, 108]]


def check_products(Taylor):
    """Truncate the two character products independently of the moment formulas."""
    X = Taylor([Fraction(-1, factorial(i)) for i in range(6)])
    q = 2-X-X**-1
    C = (1-X**2)/q
    H = C+X**2
    B = (q-1)*C

    def series(p, extra):
        def factors(weight):
            terms = [H+weight*X**(-j) for j in p]
            for i, j, a in extra:
                equal = H**2+(q-1)*C**2*X**(-p[i]-p[j])
                terms[i] = X**a*terms[i]*terms[j]+(1-X**a)*equal
                terms[j] = 1
            return prod(terms)
        return ((X+(1-X)/q)*factors(B)+(q-1)*(1-X)/q*factors(-C)).c

    for n in range(6):
        assert series([2*j+1 for j in range(n)], []) == [
            1, 0, 0, 0, 6*comb(n+1, 4), -18*comb(n, 3)-42*comb(n, 4)-24*comb(n, 5)]
    for x, extra, expected in [([50]+[11]*25, [], -6663150),
                               ([115]+[21]*46, [(0, 1, 618), (2, 3, 90)], -353720640)]:
        n = len(x)
        neighbors = [{0} for _ in x]
        for i, j, a in extra:
            for v in (i, j):
                neighbors[v].update((i, k) for k in range(a))
        p = [2*(n-1-u)+len(row) for u, row in zip(x, neighbors)]
        # The 50 singleton supports were already absorbed into p at n=26.
        assert p == ([-49]+[29]*25 if n == 26 else [481, 669, 141, 141]+[51]*43)
        assert series(p, extra) == [1, 0, 0, 0, 0, expected]
        assert coefficients(x, neighbors) == (0, expected)


def check_diagrams(cycles):
    sparse, flow = cycles["sparse"], cycles["flow"]

    def compare(base, x):
        n = len(x)
        rows = flow["interlacement"](base)
        neighbors = [{j for j in range(n, len(rows)) if rows[j] >> i & 1} for i in range(n)]
        p = [2*(n-1-u)+len(row) for u, row in zip(x, neighbors)]
        chi = [int(a == 0) for a in p]
        word, signs = sparse["expand"](base, chi, [a+c for a, c in zip(p, chi)])
        info = sparse["analyze"](word, signs)
        assert info["v2"] == info["v3"] == 0 and len(info["edges"]) == comb(n, 2)
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        fourth, fifth = coefficients(x, neighbors)
        for k, value in [(4, fourth), (5, fifth)]:
            assert sum(i**k*c for i, c in poly.items()) == factorial(k)*value
        if n >= 4:
            result, = cycles["analyze"](word, signs)["summands"]
            assert (result["fourth"], result["fifth"]) == (fourth, fifth)

    for n, a in [(3, 1), (3, 3), (4, 1), (4, 3), (5, 1)]:
        outside = list(range(n, n+a))
        compare(outside+list(range(n))+outside[::-1]+list(range(n)), list(range(n)))
    # Both binary classes, and a triple covered by three separate edges.
    compare([4, 0, 1, 4, 5, 2, 3, 5, 0, 1, 2, 3], [3, 2, 1, 0])
    compare([4, 5, 6, 0, 1, 6, 5, 4, 7, 2, 3, 7, 0, 1, 2, 3], [3, 2, 1, 0])
    compare([3, 0, 1, 3, 4, 2, 0, 4, 5, 1, 2, 5], [2, 1, 0])
    compare([3, 4, 5, 0, 1, 5, 4, 3, 2, 0, 1, 2], [2, 1, 0])
    compare([4, 0, 1, 2, 4, 3, 0, 1, 2, 3], [2, 1, 0, 3])


if __name__ == "__main__":
    cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
    four_colors()
    check_products(cycles["triangle"]["Taylor"])
    check_diagrams(cycles)
    print("Verified ten complete graphs, the color table and both order-five examples.")
