#!/usr/bin/env python3
"""Checks for notes/jones-forest-neighborhoods.md. No knot tables required."""
from itertools import combinations
from math import factorial
from pathlib import Path
from runpy import run_path

cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
tree = cycles["tree"]
many, flow = tree["many"], tree["flow"]
two, components = many["two_trees"], tree["sparse"]["components"]


def classical(a, second):
    """Two or four triangles. The edge between 2 and 3 has odd length a."""
    assert a > 0 and a % 2
    z = list(range(6, 6+a))
    w = [6+a] if second else []
    tail = [4, 5] if second else [4]
    word = [0]+z+[2, 3]+z[::-1]+w+tail+w+[0, 1]+tail+[2, 3, 1]
    lengths = [6, 6, 2+a, 2+a, 3, 3] if second else [2, 2, 4+a, 4+a, 2]
    return tree["sparse"]["expand"](word, [0]*len(lengths), lengths)


def check_diagrams():
    for a, second, fourth, fifth in [(1, False, 54, 18), (3, False, 72, -108),
                                    (1, True, 132, -36), (3, True, 150, -114)]:
        word, signs = classical(a, second)
        info, = cycles["analyze"](word, signs)["summands"]
        assert info["triangles"] == 2+2*second
        assert (info["fourth"], info["fifth"]) == (fourth, fifth)
        ns = many["graph"](info["edges"], len(info["pairs"]))
        assert two["elimination"](ns) is None
        assert ranks(ns) == (1, 0)
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        for d, c in enumerate([1, 0, 0, 0, fourth, fifth]):
            assert sum(v*i**d for i, v in poly.items()) == c*factorial(d)


def ranks(ns):
    """Build both incidence graphs, keeping parallel incidences in A."""
    assert two["locally_forest"](ns)
    assert len(list(components(range(len(ns)), ns))) == 1
    edges = [(i, j) for i, row in enumerate(ns) for j in row if i < j]
    triangles = list(many["cycles"](ns, 3))
    n, m, t = len(ns), len(edges), len(triangles)
    index = {e: i for i, e in enumerate(edges)}
    B = many["graph"]([(m+j, index[e]) for j, tri in enumerate(triangles)
                       for e in many["sides"](tri)], m+t)
    parts = list(components(range(m+t), B))
    piece = {i: k for k, block in enumerate(parts) for i in block}
    incidences = []
    for v, row in enumerate(ns):
        for comp in components(row, ns):
            k, = {piece[index[tuple(sorted((v, u)))]] for u in comp}
            incidences.append((v, n+k))
    A = many["graph"](incidences, n+len(parts))
    assert len(list(components(range(len(A)), A))) == 1
    a = len(incidences)-len(A)+1
    b = sum(map(len, B))//2-len(B)+len(parts)
    assert a+b == m-n+1-t
    return a, b


def check_paths():
    # The longest chains here attain the Fibonacci bounds at distances 4 and 5.
    for d, limit in [(2, 4), (3, 6), (4, 10), (5, 16)]:
        n = 2*d
        for fan in (False, True):
            edges = [(i, i+1) for i in range(n-1)]
            edges.append((0, 2))
            for j in range(3, n):
                # Alternately retain and retire the older end of the edge.
                edges.append((0 if fan else j-3+j % 2, j))
            ns = many["graph"](edges, n)
            assert ranks(ns) == (0, 0)
            paths = [0]*n
            stack = [[0]]
            while stack:
                path = stack.pop()
                if path[-1] == n-1:
                    paths[len(path)-1] += 1
                    continue
                for v in ns[path[-1]].difference(path):
                    if ns[v].isdisjoint(path[:-1]):
                        stack.append(path+[v])
            if fan:
                assert 2*paths[2]+paths[3] <= 4
            else:
                assert not any(paths[:d])
                assert 2*paths[d]+paths[d+1] == limit


def holes(ns, k):
    return sum(all(len(ns[v].intersection(ring)) == 2 for v in ring)
               for ring in many["cycles"](ns, k))


def check_strips():
    for k, expected in [(7, (7, 0)), (8, (2, 8)), (9, (0, 9)), (10, (0, 2)), (11, (0, 0))]:
        for extend in (False, True):
            edges = [tuple(sorted((i, (i+j) % k))) for i in range(k) for j in (1, 2)]
            if extend:
                # Subdivide one outer edge and connect its new vertex to the hub.
                edges.remove((0, 2))
                edges.extend((i, k) for i in range(3))
            ns = many["graph"](edges, k+extend)
            assert ranks(ns) == (0, 1)
            squares, pentagons = holes(ns, 4), holes(ns, 5)
            if not extend:
                assert (squares, pentagons) == expected
            assert 2*squares+pentagons <= 14
            # Formal clique labels. No plane realization is needed for this estimate.
            c4, c5 = many["coefficients"](edges, edges, [2]*len(ns))
            assert c5-6*c4 <= 30*(2*squares+pentagons)-48-54*len(ns) < 0


def check_exclusions():
    for n in (3, 4, 6):
        edges = [(i, n) for i in range(n)]+[(i, (i+1) % n) for i in range(n)]
        assert not two["locally_forest"](many["graph"](edges, n+1))
    # A rim alone is allowed, as is a vertex joined to a path.
    assert two["locally_forest"](many["graph"](list(combinations(range(3), 2)), 3))
    assert two["locally_forest"](many["graph"](edges[:-1], n+1))


if __name__ == "__main__":
    check_exclusions()
    check_paths()
    check_strips()
    check_diagrams()
    print("Verified both incidence ranks, path bounds, cyclic strips and four full Jones sums.")
