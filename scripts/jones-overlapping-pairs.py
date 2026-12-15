#!/usr/bin/env python3
"""Check the overlapping attachments in notes/jones-overlapping-pairs.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial
from pathlib import Path
from runpy import run_path

cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
tree, many, sparse = cycles["tree"], cycles["many"], cycles["sparse"]
flow = sparse["flow"]
Taylor = cycles["triangle"]["Taylor"]


def example():
    # 0 and 1 already share a triangle with 2. They both see
    # crossings 5 and 6 in the outside triangle 5,6,7.
    base = [0, 3, 4, 2, 9, 3, 4, 9, 7, 5, 6, 7, 8, 1, 0, 8, 5, 6, 2, 1]
    return sparse["expand"](base, [0]*5, [5, 5, 6, 3, 3])


def one_common():
    # 0 and 1 see different two-element subsets of 6,7,8.
    base = [0, 7, 8, 6, 1, 7, 0, 8, 1, 6]
    for u in (2, 4):
        i = base.index(0)
        z = 8+u//2
        base[i:i+1] = [u, u+1, 0, z, u, u+1, z]
    return sparse["expand"](base, [0]*6, [10, 2, 3, 3, 3, 3])


def check_colors():
    """Contract the three exceptional forms directly over binary colors.

    Use q=2^k and both roots of X^2+(q-2)X+1 in exact quadratic arithmetic.
    """
    for q in (8, 16):
        # Represent a+bX by a pair. It suffices to check a single
        # representative of the formal root since its conjugate follows.
        def mul(t, s):
            a, b = t
            c, d = s
            return a*c-b*d, a*d+b*c+(2-q)*b*d

        powers = {0: (1, 0)}
        for j in range(1, 12):
            powers[j] = mul(powers[j-1], (0, 1))
            powers[-j] = mul(powers[1-j], (2-q, -1))

        def total(terms):
            a = b = 0
            for sign, exponent in terms:
                c, d = powers[exponent]
                a += sign*c
                b += sign*d
            return a, b

        def char(u, v):
            return (-1)**((u & v).bit_count() % 2)

        def I(u):
            return int(u != 0)

        for u, v in [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]:
            # Write the two new pair members as a repeated coordinate g.
            # The signed substitute on ij in the first two cases has length -1.
            def forms():
                for e in range(q):
                    for f in range(q):
                        yield (char(e, v)*char(f, u),
                               I(e)+I(f)+I(e ^ f)-2*I(u)-2*I(v))
            triangle = total(forms())
            square = total((char(e ^ u, f), I(e)+I(e ^ v)+2*I(f)-2*I(u)-3*I(v))
                           for e in range(q) for f in range(q))
            crossed = total((char(e, f)*char(u, v),
                             I(e)+I(e ^ v)+I(f)+I(f ^ u)-3*I(u)-3*I(v))
                            for e in range(q) for f in range(q))
            both = total((char(g, z), 2*I(g)+I(z ^ u)+I(z ^ v)
                          -I(u ^ v)-2*I(u)-2*I(v)) for g in range(q) for z in range(q))
            one = total((char(g ^ v, z), 2*I(g)+I(z)+I(z ^ u)
                         -3*I(u)-2*I(v)) for g in range(q) for z in range(q))
            assert triangle == square == both
            assert crossed == one


def series(poly):
    return Taylor([Fraction(sum(i**j*c for i, c in poly.items()), factorial(j))
                   for j in range(6)])


def binary(edges, labels, x, at_zero=None):
    """Retain four sites or condition one of them to be zero and omit its H."""
    sites = [i for i in range(len(x)) if i != at_zero]
    n = len(sites)
    form = [1 << ((i+n) % (2*n)) for i in range(2*n)]
    totals = Counter()
    degree = Counter(i for e in edges for i in e)

    def toggle(i, j):
        if at_zero in (i, j):
            return
        a, b = sites.index(i), sites.index(j)
        form[a] ^= 1 << b
        form[b] ^= 1 << a

    for i, j in edges:
        toggle(i, j)
    for s, m in labels.items():
        for i, j in combinations(s, 2):
            if m % 2:
                toggle(i, j)
        mask = sum(1 << sites.index(i) for i in s if i != at_zero)
        if mask:
            totals[mask] += m
    for a, i in enumerate(sites):
        totals[1 << (n+a)] = 2
        totals[1 << a] += 2*x[i]-2*degree[i]-sum(m for s, m in labels.items() if i in s)
    return series(flow["evaluate"](form, totals))


def check_diamond(labels, r, parent, subtract=False):
    """Compare with the complete binary sum on a diamond with attached triangles."""
    edges = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    x = [v+1 for v in r]+[3]
    counts = Counter(labels)
    if subtract:
        counts[0, 1] -= 1
    full = binary(edges, counts, x)
    fixed = binary(edges, counts, x, parent)

    # Sum the additional short triangles directly with the parent color fixed.
    X = Taylor([Fraction(-1, factorial(i)) for i in range(6)])
    q = 2-X-X**-1
    C = (1-X**2)/q
    H = C+X**2
    F = C*X**-3
    diag = (1-X)*(H**2+(q-1)*F**2)
    U = X*(H+(q-1)*F)**2+diag
    V = X**-4*(X*(H-F)**2+diag)
    count = 1+sum(r)
    direct = U**count*H*fixed+V**count*(full-H*fixed)
    sets = labels[:]
    for _ in range(count):
        j = len(x)
        edges.extend([(parent, j), (parent, j+1), (j, j+1)])
        sets.append((j, j+1))
        x.extend((1, 1))
    fourth, fifth = many["coefficients"](edges, sets, x, subtract=(0, 1) if subtract else None)
    assert direct.c == [1, 0, 0, 0, fourth, fifth], (direct.c, fourth, fifth)
    assert fifth < 6*fourth


def self_test():
    check_colors()
    word, signs = example()
    part, = cycles["analyze"](word, signs)["summands"]
    assert len(signs) == 37 and part["diamond"] and not part["subtracted_label"]
    assert (part["fourth"], part["fifth"]) == (0, -210)
    poly = flow["evaluate"](*flow["binary_data"](word, signs))
    assert series(poly).c == [1, 0, 0, 0, 0, -210]
    other, = cycles["analyze"](*one_common())["summands"]
    assert other["subtracted_label"] and not other["diamond"]
    assert (other["fourth"], other["fifth"]) == (-6, -168)
    # Both orientations, a signed short side, a long side and triple labels.
    check_diamond([(0, 1)], (0, 0, 0), 2)
    check_diamond([(0, 2), (1, 3)], (1, 0, 1), 0)
    check_diamond([(0, 3), (1, 3)], (1, 1, 1), 1, subtract=True)
    check_diamond([(0, 1)]*3, (0, 1, 0), 1)
    check_diamond([(0, 1, 3), (0, 1, 2), (0, 1)], (1, 1, 0), 2)
    check_diamond([(0, 1, 2)]*2+[(0, 2), (1, 2), (0, 3), (1, 3)],
                  (1, 0, 0), 0, subtract=True)
    print("Verified the overlapping attachments, the diamond correction and the 37-crossing example.")


if __name__ == "__main__":
    self_test()
