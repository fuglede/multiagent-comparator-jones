#!/usr/bin/env python3
"""Check nested pentagons and the example from jones-nested-pentagons.md."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

geometry = run_path(str(Path(__file__).with_name("jones-chord-period.py")))
cycles, many = geometry["cycles"], geometry["many"]


def example():
    base = [11, 0, 8, 9, 11, 12, 1, 10, 12, 13, 2, 0, 13,
            14, 3, 1, 14, 15, 4, 2, 15, 16, 10, 3, 16, 17,
            5, 6, 4, 17, 7, 5, 18, 8, 6, 18, 9, 7]
    lengths = [8, 6, 6, 6, 8, 3, 6, 4, 6, 3, 6]
    return cycles["sparse"]["expand"](base, [0]*11, lengths)


def holes(ns, k):
    return [ring for ring in many["cycles"](ns, k)
            if all(len(ns[i] & set(ring)) == 2 for i in ring)]


def check_example():
    word, signs = example()
    data = cycles["analyze"](word, signs)
    info, = data["summands"]
    assert len(signs) == 92 and data["erased"] == 0
    assert (info["triangles"], info["cycle_rank"]) == (11, 12)
    assert (info["v2"], info["v3"], info["fourth"], info["fifth"]) == (0, 0, 192, -222)
    assert info["chord_period"] == 10
    names = {x-1: i for i, (x, _) in enumerate(info["pairs"])}
    w = [names[i] for i in word if i in names]
    ns = geometry["chord_graph"](w)
    assert many["excess_atom"](ns) == ns and not many["two_trees"]["locally_forest"](ns)
    geometry["check"](w, 10)
    p, q = holes(ns, 5)
    assert len(holes(ns, 4)) == 3 and len(set(p) & set(q)) == 4
    x, = set(p)-set(q)
    y, = set(q)-set(p)
    assert ns[x] == ns[y] and x not in ns[y]
    assert many["score"](ns, 60) <= 30*2-36*3


def check_nesting(k, copies):
    # Circle graphs only. Duplicating one level creates arbitrarily many
    # options in that position, regardless of plane checkerboard parity.
    w = geometry["band"](k)
    choices = [0]+list(range(k, k+copies-1))
    w[w.index(0):w.index(0)+1] = choices
    j = w.index(0, 1)
    w[j:j+1] = choices[::-1]
    ns = geometry["chord_graph"](w)
    geometry["check"](w, k)
    _, (region,) = geometry["faces"](w, ns)
    arcs = []
    for i in choices:
        u, v = [j for j, x in enumerate(w) if x == i]
        if not (region >> i & 1):
            u, v = v, u
        arcs.append({(u+t) % len(w) for t in range((v-u) % len(w))})
    assert all(a < b or b < a for a, b in combinations(arcs, 2))
    pentagons = [p for p in holes(ns, 5) if 0 in p]
    assert pentagons
    for pentagon in pentagons:
        rest = set(pentagon)-{0}
        assert all(all(len(ns[t] & (rest | {i})) == 2 for t in rest | {i}) for i in choices)


if __name__ == "__main__":
    check_example()
    for period in (9, 10):
        check_nesting(period, 4)
    print("Verified chord nesting, square charges and the 92-crossing period-ten example.")
