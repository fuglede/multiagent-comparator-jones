#!/usr/bin/env python3
"""Check common levels and the examples in jones-common-levels.md."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

nested = run_path(str(Path(__file__).with_name("jones-nested-pentagons.py")))
geometry, holes = nested["geometry"], nested["holes"]
cycles, many = nested["cycles"], nested["many"]


def circuits(ns, weight, k):
    """Directed cycles making one turn, each starting at its least vertex."""
    def extend(path, left):
        x = path[-1]
        for y in ns[x]:
            step = weight[x, y]
            if step == left and y == path[0]:
                yield path
            elif 0 < step < left and y > path[0] and y not in path:
                yield from extend(path+[y], left-step)

    for i in range(len(ns)):
        yield from extend([i], k)


def check(word, k, compulsory, levels=None):
    ns = geometry["chord_graph"](word)
    geometry["check"](word, k)
    assert many["excess_atom"](ns) == ns
    assert geometry["triangle_rank"](ns) == len(list(many["cycles"](ns, 3)))
    _, (cell,) = geometry["faces"](word, ns)
    weight = geometry["geometric_lengths"](word, ns, cell)
    if levels is None:
        levels = [i % k for i in range(len(ns))]
    assert all((levels[i]+w-levels[j]) % k == 0 for (i, j), w in weight.items())
    rings = list(circuits(ns, weight, k))
    assert set.intersection(*(set(r) for r in rings)) == compulsory
    assert set.intersection(*({levels[i] for i in r} for r in rings)) == compulsory
    components = many["sparse"]["components"]
    assert many["connected_neighborhoods"](ns) == (not compulsory)
    for i, row in enumerate(ns):
        parts = list(components(row, ns))
        assert len(parts) == 1+(i in compulsory)
        if i in compulsory:
            # Split i along its two neighborhood components.
            split = [r.copy() for r in ns]
            split[i] = parts[0]
            split.append(parts[1])
            for j in parts[1]:
                split[j].remove(i)
                split[j].add(len(ns))
            assert len(list(components(range(len(split)), split))) == 1
            assert geometry["triangle_rank"](split) == sum(map(len, split))//2-len(split)+1
    return ns, rings


def supports_possible(word, ns):
    """Can all edges outside consecutive clique strings join opposite bits?"""
    forced = [row.copy() for row in ns]
    for i in range(len(word)):
        for length in (2, 3):
            block = (word+word)[i:i+length]
            if all(y in ns[x] for x, y in combinations(block, 2)):
                for x in block:
                    forced[x].difference_update(block)
    colors = {}
    for i in range(len(ns)):
        if i in colors:
            continue
        colors[i] = 0
        stack = [i]
        while stack:
            x = stack.pop()
            for y in forced[x]:
                if y not in colors:
                    stack.append(y)
                if colors.setdefault(y, 1-colors[x]) == colors[x]:
                    return False
    return True


def check_examples():
    for k in (7, 8):
        word = geometry["band"](k)
        ns, rings = check(word, k, set())
        assert supports_possible(word, ns) == (k == 8)
        if k == 8:
            assert len(holes(ns, 4)) == 2 and len(holes(ns, 5)) == 8
            assert all(set(r) in [set(c) for c in rings]
                       for n in (4, 5) for r in holes(ns, n))
        missing = word.copy()
        missing[2:4] = reversed(missing[2:4])
        check(missing, k, {0})
        dup = [k]+word
        dup.insert(dup.index(0, 2)+1, k)
        ns, rings = check(dup, k, set())
        assert not many["two_trees"]["locally_forest"](ns)
        assert not supports_possible(dup, ns)
        assert any(k in r for r in rings) and any(0 in r for r in rings)

    base = [v for i in range(8) for v in [8+i, i, (i-2) % 8, 8+i]]
    word, signs = cycles["sparse"]["expand"](base, [0]*8, [6]*8)
    data = cycles["analyze"](word, signs)
    info, = data["summands"]
    assert len(signs) == 72 and data["erased"] == 0
    assert (info["triangles"], info["cycle_rank"]) == (8, 9)
    assert (info["v2"], info["v3"], info["fourth"], info["fifth"]) == (0, 0, 132, 360)
    names = {x-1: i for i, (x, _) in enumerate(info["pairs"])}
    ns = geometry["chord_graph"]([names[v] for v in word if v in names])
    assert len(holes(ns, 4)) == 2 and len(holes(ns, 5)) == 8


if __name__ == "__main__":
    check_examples()
    print("Verified compulsory levels, vertex splitting and the 72-crossing example.")
