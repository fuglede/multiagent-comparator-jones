#!/usr/bin/env python3
"""Checks for the partial 2-tree theorem. Use jones-sparse-cycles.py for diagrams."""
from collections import Counter
from itertools import combinations, product
from math import factorial
from pathlib import Path
from runpy import run_path

cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
tree = cycles["tree"]
many, flow = tree["many"], tree["flow"]
two = many["two_trees"]


def book(n):
    return [(0, 1)]+[(i, j+2) for j in range(n) for i in (0, 1)]


def fan(n):
    return [(0, 1)]+[(i, j+1) for j in range(1, n+1) for i in (0, j)]


def classical(t):
    tips = list(range(2, t+2))
    word = [0]+tips+[t+2, 1, 0, t+2]+tips[::-1]+[1]
    return tree["sparse"]["expand"](word, [0, 0]+[1]*t, [2*t+3, 2*t+1]+[1]*t)


def check_moments(poly, fourth, fifth):
    for d, coefficient in enumerate((1, 0, 0, 0, fourth, fifth)):
        assert sum(c*i**d for i, c in poly.items()) == factorial(d)*coefficient


def check_polynomial(edges, labels, x, subtract=None):
    coeff = many["coefficients"](edges, labels, x, subtract=subtract)
    signed = Counter(labels)
    if subtract is not None:
        signed[subtract] -= 1
    poly = two["polynomial"](edges, signed, x)
    check_moments(poly, *coeff)
    if 3 in x and not subtract:
        t = len(edges)-len(x)+1
        assert 3*coeff[1]-19*coeff[0] <= 3*(8*t-108)
    else:
        assert coeff[1] < 6*coeff[0]
    return poly


def check_selections():
    # Weight a specified five-vertex graph by the proper three-colorings
    # of each connected spanning selection with minimum degree two.
    ring = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
    bipartite = book(3)[1:]
    for edges, expected in [(ring, 30), (ring+[(0, 2)], -6), (fan(3), -18),
                            (bipartite, -60), (book(3), -36), (bipartite+[(2, 3)], -96)]:
        ns = many["graph"](edges, 5)
        total = 0
        for n in range(5, len(edges)+1):
            for sub in combinations(edges, n):
                adj = many["graph"](sub, 5)
                if min(map(len, adj)) < 2:
                    continue
                # Exclude two triangles meeting only at a vertex.
                if n == 6 and max(map(len, adj)) == 4:
                    continue
                choices = sum(all(c[i] != c[j] for i, j in sub)
                              for c in product(range(3), repeat=5))
                total -= (-2)**n*choices//32
        assert total == two["five_vertex_terms"](ns, many["cycles"](ns, 5)) == expected


def check_four():
    weights = Counter()
    for colors in product((1, 2, 3), repeat=4):
        u, v, r, s = colors
        distinct = sum(a != b for a, b in combinations(colors, 2))
        nonzero = sum(bool(a ^ b ^ c) for a, b, c in combinations(colors, 3))
        power = int(bool(u ^ v ^ r ^ s))-nonzero+distinct-4
        weights[power, (-1)**(distinct-int(u != v))] += 1
    assert weights == {(-8, 1): 3, (-4, -1): 24, (-4, 1): 18, (0, 1): 30, (0, -1): 6}
    assert sum(p*s*n for (p, s), n in weights.items()) == 0
    whole, pair = (0, 1, 2, 3), (2, 3)
    # Compare against the original binary sum, with no intermediate reductions.
    for labels, expected in [([whole, pair], (30, -102)),
                             ([whole]*2+book(2), (84, -456)),
                             ([whole, (0, 2, 3), (0, 2), (0, 3)], (54, -246)),
                             ([(0, 2, 3), (1, 2, 3), (0, 1)], (42, -198)),
                             ([(0, 2, 3), pair, (1, 2), (1, 3), (0, 1)], (42, -204)),
                             ([pair, pair, (0, 1)], (30, -102))]:
        assert tree["compare"](book(2), labels, [1, 1, 2, 1]) == expected


def check_families():
    for t in (2, 3, 7):
        w, s = classical(t)
        info, = cycles["analyze"](w, s)["summands"]
        assert info["triangles"] == t and len(s) == 7*t+9
        assert (info["fourth"], info["fifth"]) == (3*t*(t+1), -3*t*(t+1)*(2*t+1))
        poly = check_polynomial(book(t), [(0, 1)], [0, 1]+[2]*t)
        if t == 2:
            assert poly == flow["evaluate"](*flow["binary_data"](w, s))
    for t in (3, 6):
        for edges in (book(t), fan(t)):
            x = [3]+[2]*(t-3)+[1]*4
            check_polynomial(edges, edges, x)
            check_polynomial(edges, [e for e in edges if e[0] > 0], x)
            check_polynomial(edges, edges, [0, 1]+[2]*t)
        check_polynomial(book(t), [(0, 2), (1, 2)], [1, 1, 3]+[2]*(t-3)+[1, 1],
                         subtract=(0, 1))
    # A triangle with triple labels next to an edge with a character.
    check_polynomial(book(3), [(0, 1, 2)], [1, 1, 3, 1, 1])
    check_polynomial(book(3), [(0, 1, 2), (0, 1, 3), (0, 1)], [1, 1, 3, 1, 1])
    # An induced square or pentagon with three triangles on its first edge.
    for n in (4, 5):
        path = [0]+list(range(5, n+3))+[1]
        edges = book(3)+[tuple(sorted(e)) for e in zip(path, path[1:])]
        check_polynomial(edges, edges, [2, 2, 1, 1, 1, 2]+[1]*(n-3))
    # Regression on the first diagram needing the determinant test.
    demo = run_path(str(Path(__file__).with_name("jones-fifteen-triangles.py")))
    _, x, _, blocks, sets = demo["construction"]()
    edges = [e for block in blocks for e in combinations(block, 2)]
    assert two["polynomial"](edges, sets, x) == tree["polynomial"](edges, sets, x)


def check_graphs():
    for n in (3, 6):
        assert two["elimination"](many["graph"](book(n), n+2))
        assert two["elimination"](many["graph"](fan(n), n+2))
    for edges, n in [(list(combinations(range(4), 2)), 4),
                     (book(2)+[(2, 4), (3, 4)], 5)]:
        assert two["elimination"](many["graph"](edges, n)) is None


if __name__ == "__main__":
    check_graphs()
    check_selections()
    check_four()
    check_families()
    print("Verified the five-vertex terms, four-set restoration, full polynomials and classical books.")
