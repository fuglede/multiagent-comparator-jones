#!/usr/bin/env python3
"""Check the overlapping assignments in jones-period-nine.md."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

nested = run_path(str(Path(__file__).with_name("jones-nested-pentagons.py")))
geometry, holes = nested["geometry"], nested["holes"]
cycles, many = nested["cycles"], nested["many"]


def example():
    base = [0, 10, 7, 8, 10, 11, 1, 9, 11, 12, 2, 0, 12,
            13, 3, 1, 13, 14, 4, 2, 14, 15, 9, 3, 15, 16, 5, 6, 4, 16, 7, 5, 8, 6]
    lengths = [7, 6, 6, 6, 8, 3, 5, 5, 3, 6]
    return cycles["sparse"]["expand"](base, [0]*10, lengths)


def levels(word, ns):
    _, (cell,) = geometry["faces"](word, ns)
    weights = geometry["geometric_lengths"](word, ns, cell)
    h = {0: 0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in ns[i]:
            level = (h[i]+weights[i, j]) % 9
            if j not in h:
                stack.append(j)
            assert h.setdefault(j, level) == level
    assert len(h) == len(ns)
    return h


def patterns():
    """Count patterns through a repeated position and its two neighbors."""
    uses = Counter()
    for i in range(9):
        ring = [(i+s) % 9 for s in (0, 1, 3, 5, 7)]
        for j, v in enumerate(ring):
            uses[ring[j-1], v, ring[(j+1) % 5]] += 1
    assert all(uses[i, (i+2) % 9, (i+4) % 9] == 3 for i in range(9))
    assert all(uses[i, (i+k) % 9, (i+3) % 9] == 1 for i in range(9) for k in (1, 2))
    assert len(uses) == 27


def check_example():
    word, signs = example()
    data = cycles["analyze"](word, signs)
    info, = data["summands"]
    assert len(signs) == 82 and data["erased"] == 0
    assert (info["triangles"], info["cycle_rank"]) == (10, 11)
    assert (info["v2"], info["v3"], info["fourth"], info["fifth"]) == (0, 0, 180, -84)
    assert info["chord_period"] == 9
    names = {x-1: i for i, (x, _) in enumerate(info["pairs"])}
    w = [names[i] for i in word if i in names]
    ns = geometry["chord_graph"](w)
    assert many["excess_atom"](ns) == ns and not many["two_trees"]["locally_forest"](ns)
    geometry["check"](w, 9)
    h = levels(w, ns)
    # Each pattern has two choices for a single repeated position.
    groups = {}
    for ring in holes(ns, 5):
        groups.setdefault(frozenset(h[i] for i in ring), []).append(set(ring))
    assert len(groups) == 3
    reused = Counter()
    for first, second in groups.values():
        x, = first-second
        y, = second-first
        assert h[x] == h[y]
        terminals = first & second & ns[x] & ns[y]
        assert {(h[i]-h[x]) % 9 for i in terminals} == {2, 7}
        reused[frozenset(terminals | {x, y})] += 1
        L, M, N, R = [next(i for i in ns[x] & ns[y] if (h[i]-h[x]) % 9 == v)
                      for v in (7, 8, 1, 2)]
        assert M in ns[L] and N in ns[M] and R in ns[N]
    assert list(reused.values()) == [3]
    assert set(reused) <= {frozenset(c) for c in holes(ns, 4)}
    # Count the actual five-sets independently of the choice of a hub.
    shapes = Counter(tuple(sorted(len(ns[i] & set(sub)) for i in sub))
                     for sub in combinations(range(len(ns)), 5))
    wheels = shapes[3, 3, 3, 3, 4]
    bipartite = sum(1 for i, j in combinations(range(len(ns)), 2) if j not in ns[i]
                    for triple in combinations(ns[i] & ns[j], 3)
                    if all(a not in ns[b] for a, b in combinations(triple, 2)))
    assert wheels == 2 and bipartite == 0
    assert 126*len(reused) <= 96*wheels+60*bipartite
    assert many["score"](ns, 60) <= 30*len(groups)


if __name__ == "__main__":
    patterns()
    check_example()
    print("Verified the period-nine patterns, wheel counts and 82-crossing example.")
