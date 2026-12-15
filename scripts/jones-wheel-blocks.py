#!/usr/bin/env python3
"""Independent sums and structural checks for notes/jones-wheel-blocks.md."""
from collections import Counter
from itertools import combinations, product
from math import factorial
from pathlib import Path
from runpy import run_path

cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
tree = cycles["tree"]
many, flow = tree["many"], tree["flow"]
two = many["two_trees"]
wheel = [(i, 4) for i in range(4)]+[(0, 1), (1, 2), (2, 3), (0, 3)]


def example(a):
    z = list(range(5, 5+a))
    w = 5+a
    word = z+[4, 0]+z[::-1]+[2, 1, 3, w, 4, 2, w, 0, 3, 1]
    return tree["sparse"]["expand"](word, [0]*5, [2+a, 4, 5, 4, 3+a])


def check_classical():
    for a, fourth, fifth in [(1, 102, -54), (3, 120, -132)]:
        word, signs = example(a)
        info, = cycles["analyze"](word, signs)["summands"]
        assert len(signs) == 29+3*a
        assert info["triangles"] == info["cycle_rank"] == 4
        assert (info["fourth"], info["fifth"]) == (fourth, fifth)
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        for d, c in enumerate([1, 0, 0, 0, fourth, fifth]):
            assert sum(v*i**d for i, v in poly.items()) == c*factorial(d)


def check_table():
    counts = Counter()
    for n in range(5, 9):
        for edges in combinations(wheel, n):
            ns = many["graph"](edges, 5)
            if any(len(list(many["sparse"]["components"](set(range(5))-{v}, ns))) > 1
                   for v in range(5)):
                continue
            c = sum(all(colors[u] != colors[v] for u, v in edges)
                    for colors in product(range(3), repeat=5))
            counts[n, c] += 1
    assert counts == {(5, 30): 4, (6, 18): 12, (6, 30): 2,
                      (7, 6): 4, (7, 12): 4, (8, 6): 1}
    ns = many["graph"](wheel, 5)
    total = sum(-(-2)**n*c//32*m for (n, c), m in counts.items())
    assert total == two["five_vertex_terms"](ns, many["cycles"](ns, 5)) == -192
    assert many["score"](ns, 96) == -96
    assert list(many["block_savings"](ns, 90)) == [(3, 132)]


def check_graphs():
    assert not many["applies"](many["graph"](list(combinations(range(4), 2)), 4))
    octahedron = wheel+[(i, 5) for i in range(4)]
    assert not many["applies"](many["graph"](octahedron, 6))
    # k wheels meeting along one edge. The cycle space is spanned by triangles.
    for k in (1, 2, 4):
        edges = {(0, 1)}
        for j in range(k):
            v = [0, 1, 3*j+2, 3*j+3, 3*j+4]
            edges.update((v[a], v[b]) for a, b in wheel)
        ns = many["graph"](edges, 3*k+2)
        assert not two["locally_forest"](ns) and many["applies"](ns)
        assert len(list(many["triangle_pieces"](ns))) == 1
        assert len(edges)-len(ns)+1 == 4*k
        assert many["score"](ns, 96) <= -96*k
        (extra, gain), = many["block_savings"](ns, 90)
        assert extra == 4*k-1 and gain >= 102*k+13*(k//2)+30*(k % 2)
    # A redundant path between opposite rim vertices puts the graph at upper rank.
    assert many["applies"](many["graph"](wheel+[(0, 5), (2, 5)], 6))


def check_restorations():
    # The pair 02 is missing. Both 1 and 3 are common neighbors and 13 is absent.
    rim = wheel[4:]
    for labels, correction, terms in [
            ([(0, 1, 2), (0, 2), (0, 3), (2, 3)], 12, (96, -216)),
            ([(0, 1, 2), (0, 2, 3)], 24, (96, -204)),
            ([(0, 1, 2)]*2+rim, 18, (120, -330)),
            ([(0, 1, 2, 4), (0, 2), (0, 3), (2, 3), (3, 4)], 18, (108, -336))]:
        x = [2, 2, 2, 1, 1]
        assert tree["promote"](wheel, labels, x)[3] == correction
        assert tree["compare"](wheel, labels, x) == terms
    assert tree["compare"](wheel, rim, [3, 2, 1, 1, 1]) == (54, -258)


def check_divisors():
    # A wheel with branches attached to its hub. A short bridge to the tip
    # of each A1 turns the duplicate pair into two U1 branches.
    for gaps, factors in [(0, [143]), (1, [1055])]:
        edges = wheel[:]
        labels = [(0, 4), (2, 4)]
        x = [2, 2, 1, 1, 3]
        for _ in range(2):
            parent = 4
            if gaps:
                parent = len(x)
                edges.append((4, parent))
                x.append(1)
            i = len(x)
            edges.extend([(parent, i), (parent, i+1), (i, i+1), (i, i+2)])
            labels.append((i, i+1))
            x.extend([1, 1, 2])
        ns = many["graph"](edges, len(x))
        assert tree["large_block_divisors"](ns, labels, x) == factors
    demo = run_path(str(Path(__file__).with_name("jones-fifteen-triangles.py")))
    _, x, _, blocks, sets = demo["construction"]()
    edges = [e for block in blocks for e in combinations(block, 2)]
    ns = many["graph"](edges, len(x))
    divisors = tree["large_block_divisors"](ns, sets, x)
    assert {7, 37} <= set(divisors)
    tree["verify_divisors"](tree["polynomial"](edges, sets, x), {"divisors": divisors})


if __name__ == "__main__":
    check_table()
    check_graphs()
    check_divisors()
    check_classical()
    check_restorations()
    print("Verified the wheel table, graph tests, cut factors and seven full Jones sums.")
