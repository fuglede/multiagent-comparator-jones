#!/usr/bin/env python3
"""Compare deletion, boundary rank and the two induced graph certificates."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

geometry = run_path(str(Path(__file__).with_name("jones-chord-period.py")))
many, cycles = geometry["many"], geometry["cycles"]


def check_witness(ns, vertices):
    n = len(vertices)
    assert n in (4, 6) and len(set(vertices)) == n
    for i, j in combinations(range(n), 2):
        adjacent = n == 4 or i//2 != j//2
        assert (vertices[i] in ns[vertices[j]]) == adjacent


def check(word):
    ns = geometry["chord_graph"](word)
    t, left = many["triangle_remainder"](ns)
    assert (not left) == (t == geometry["triangle_rank"](ns))
    assert many["applies"](ns) == (not left)
    if left:
        witness = many["triangle_obstruction"](ns, word, left)
        check_witness(ns, witness)
    return t, len(left)


def multipartite(sizes):
    groups = []
    offset = 0
    for n in sizes:
        groups.append(list(range(offset, offset+n)))
        offset += n
    return sum(groups, [])+sum([g[::-1] for g in groups], [])


def check_graphs():
    # A book, two cones, an octahedron, two octahedra sharing a
    # wheel, and a four-clique in a larger graph.
    for sizes, expected in [([1, 1, 9], (9, 0)), ([1, 2, 2], (4, 0)),
                            ([1, 3, 5], (15, 0)), ([2, 2, 2], (8, 8)),
                            ([2, 2, 3], (12, 12)), ([1, 2, 2, 3], (28, 28))]:
        word = multipartite(sizes)
        for w in (word, word[::-1]):
            for i in range(len(w)):
                assert check(w[i:]+w[:i]) == expected
    # Extra triangle on an edge of an octahedron. The new vertex
    # disappears before the witness is extracted.
    word = multipartite([2, 2, 2])
    word = word[:1]+[6]+word[1:3]+[6]+word[3:]
    assert check(word) == (9, 8)
    for k in (7, 8, 9):
        word = geometry["band"](k)
        assert check(word) == (k, 0)


def octahedron():
    edges = [(1, 2), (3, 4), (5, 1), (0, 3), (2, 5), (4, 0)]
    return [v for i, edge in enumerate(edges, 6) for v in [i, *edge, i]]


def check_classical():
    for shape, base, lengths, size in [
            ("K4", [4, 0, 1, 4, 5, 2, 3, 5, 0, 1, 2, 3], [1, 3, 5, 7], 26),
            ("octahedron", octahedron(), [4, 4, 6, 6, 8, 8], 54)]:
        word, signs = cycles["sparse"]["expand"](base, [0]*len(lengths), lengths)
        data = cycles["analyze"](word, signs)
        info, = data["summands"]
        assert len(signs) == size and data["erased"] == 0
        assert info["v2"] == info["v3"] == 0
        assert data["result"] == "Jones differs from one"
        if shape == "K4":
            assert info["degree_factor"] == 0 and info["fourth"] == 30
        else:
            assert min(info["degree_margins"]) == 2 and info["degree"] == 12
        witness = info["triangle_obstruction"]
        assert witness["graph"] == shape
        check_witness(many["graph"](info["edges"], len(info["pairs"])), witness["vertices"])


if __name__ == "__main__":
    check_graphs()
    check_classical()
    print("Verified deletion against binary rank and both witnesses on classical diagrams.")
