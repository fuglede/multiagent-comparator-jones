#!/usr/bin/env python3
"""Clique separator checks for notes/jones-clique-separators.md."""
from pathlib import Path
from runpy import run_path

cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
many = cycles["many"]


def check_pentagon():
    # A triangle on each edge of a pentagon and a wheel at one vertex.
    base = []
    for i in range(5):
        base.extend([i+5, i+14, (i+1) % 5, i, i+14, i+5])
    k = base.index(0)
    base[k:k+1] = [12, 20, 10, 13, 11, 19, 0, 10, 19, 12, 11, 13, 20]
    lengths = [16]+[6]*4+[2]*5+[3, 2, 3, 2]
    word, signs = cycles["sparse"]["expand"](base, [0]*14, lengths)
    assert len(signs) == 95
    info, = cycles["analyze"](word, signs)["summands"]
    assert info["triangles"] == 9 and info["cycle_rank"] == 10
    assert info["chord_period"] == 10
    assert (info["fourth"], info["fifth"]) == (96, 36)
    ns = many["graph"](info["edges"], 14)
    assert not many["two_trees"]["locally_forest"](ns)
    assert many["triangle_edge_rank"](ns) == 10
    atom = many["excess_atom"](ns)
    assert len(atom) == 5 and all(len(row) == 2 for row in atom)
    assert many["applies"](ns)


def check_splits():
    # The square of a seven-cycle has rank eight and seven triangles.
    # It has no clique separator. Glue a wheel to it on a clique of
    # each possible size, including a disjoint union.
    strip = [(i, (i+k) % 7) for i in range(7) for k in (1, 2)]
    wheel = [(i, 4) for i in range(4)]+[(i, (i+1) % 4) for i in range(4)]
    for size in range(4):
        names = list(range(size))+list(range(7, 12-size))
        v = dict(zip([0, 1, 4, 2, 3], names))
        ns = many["graph"](strip+[(v[i], v[j]) for i, j in wheel], 12-size)
        assert not many["two_trees"]["locally_forest"](ns)
        assert many["excess_atom"](ns) == many["graph"](strip, 7)
        assert many["applies"](ns)
    # A full wheel with a length-two path between opposite rim vertices
    # remains a single atom. Cover both path edges with triangles.
    ns = many["graph"](wheel+[(1, 5), (3, 5), (1, 6), (5, 6), (3, 7), (5, 7)], 8)
    assert many["triangle_edge_rank"](ns) == 7
    atom = many["excess_atom"](ns)
    assert len(atom) == 6 and many["triangle_edge_rank"](atom) == 4
    assert many["applies"](ns)


if __name__ == "__main__":
    check_pentagon()
    check_splits()
    print("Verified the 95-crossing example and all four sizes of separating clique.")
