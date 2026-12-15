#!/usr/bin/env python3
"""Check the rank test, path budgets and examples in jones-cycle-edge.md."""
from itertools import combinations
from math import comb, factorial
from pathlib import Path
from runpy import run_path

cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
many, flow = cycles["many"], cycles["flow"]


def check_bounds(ns, u, v):
    assert v in ns[u] and not ns[u] & ns[v]
    t = sum(1 for _ in many["cycles"](ns, 3))
    assert many["triangle_edge_rank"](ns) == t
    assert sum(map(len, ns))//2 - len(ns) == t
    assert many["applies"](ns)
    q = D = 0
    for i, j in combinations(range(len(ns)), 2):
        m = len(ns[i] & ns[j])
        if i in ns[j]:
            q += comb(m, 2)
        else:
            D += comb(m, 3)
    U, V = ns[u]-{v}, ns[v]-{u}
    A = sum(len(ns[i] & V) for i in U)
    B = sum(1 for k, row in enumerate(ns)
            if k not in U | V | {u, v}
            for i in row & U for j in row & V if i not in ns[j])
    assert many["score"](ns, 60) <= 60*A+30*B-36*D < 48+6*t+30*q
    return A, B


def check_graphs():
    # Terminals in one block. The two sides of the wheel are opposite edges.
    rim = [(i, (i+1) % 4) for i in range(4)]
    wheel = rim+[(i, 4) for i in range(4)]
    paired = [(0, 5), (1, 5), (2, 6), (3, 6), (5, 6)]
    assert check_bounds(many["graph"](wheel+paired, 7), 5, 6) == (2, 2)
    # Distance two in each of two blocks. Three choices on each side.
    rename = [2, 5, 6, 7, 8]
    double = wheel+[(rename[i], rename[j]) for i, j in wheel]
    assert check_bounds(many["graph"](double+[(0, 6)], 9), 0, 6) == (0, 9)
    # The square of a seven-cycle has rank one beyond its triangles.
    # Adding a bridge and a wheel preserves the excess in T.
    strip = [(i, (i+k) % 7) for i in range(7) for k in (1, 2)]
    ns = many["graph"](strip+[(6, 7)]+[(i+7, j+7) for i, j in wheel], 12)
    assert many["triangle_edge_rank"](ns) == 12
    assert len(list(many["cycles"](ns, 3))) == 11
    # Extra leaves and isolated vertices do not change the test.
    ns = many["graph"](wheel+[(3, 5), (1, 5), (5, 6)], 8)
    assert many["triangle_edge_rank"](ns) == 4 and many["applies"](ns)


def check_diagrams():
    # Each example adds a path between opposite rim vertices of a wheel.
    for path, lengths, expected, paths in [
            ([5, 1, 3, 5], [3, 4, 3, 6, 6, 2], (132, -24), (3, 0)),
            ([5, 1, 9, 6, 5, 9, 3, 6], [3, 4, 3, 6, 6, 3, 3], (78, 30), (0, 3))]:
        n = len(lengths)
        base = [n, 4, 0, n, 2]+path+[n+1, 4, 2, n+1, 0, 3, 1]
        word, signs = cycles["sparse"]["expand"](base, [0]*n, lengths)
        info, = cycles["analyze"](word, signs)["summands"]
        assert info["cycle_rank"] == 5 and info["triangles"] == 4
        assert (info["fourth"], info["fifth"]) == expected
        ns = many["graph"](info["edges"], n)
        assert not many["two_trees"]["locally_forest"](ns)
        assert check_bounds(ns, 3, 4) == paths
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        for d, c in enumerate([1, 0, 0, 0, *expected]):
            assert sum(v*i**d for i, v in poly.items()) == c*factorial(d)


if __name__ == "__main__":
    check_graphs()
    check_diagrams()
    print("Verified the rank test, path bounds and full Jones sums at 38 and 45 crossings.")
