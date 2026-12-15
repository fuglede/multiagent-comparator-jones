#!/usr/bin/env python3
"""Compute the low Jones terms when the negative crossings have one label.

Input a braid width and signed generators or a signed Gauss word (--gauss).
Both occurrences of a crossing have its writhe sign. The input should be
a classical knot diagram after erasures. Use --mirror to interchange signs.
See notes/jones-one-negative-class.md.
"""
import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
from runpy import run_path

flow = run_path(str(Path(__file__).with_name("jones-seifert-flow.py")))


def circles(word):
    """At an oriented smoothing exit on the other visit."""
    occurrences = defaultdict(list)
    for i, x in enumerate(word):
        occurrences[x].append(i)
    nxt = {}
    for i, j in occurrences.values():
        nxt[i], nxt[j] = (j+1) % len(word), (i+1) % len(word)
    cycles, seen = [], set()
    for start in range(len(word)):
        if start in seen:
            continue
        p = start
        cycle = []
        while p not in seen:
            seen.add(p)
            cycle.append(word[p])
            p = nxt[p]
        assert p == start
        cycles.append(cycle)
    return cycles


def shortest(graph, u, v):
    """Distance, number of shortest vertex paths and one of them."""
    distance, count, previous = {u: 0}, {u: 1}, {}
    queue = deque([u])
    while queue:
        i = queue.popleft()
        for j in graph[i]:
            if j not in distance:
                queue.append(j)
                distance[j] = distance[i]+1
                count[j] = 0
                previous[j] = i
            if distance[j] == distance[i]+1:
                count[j] += count[i]
    path = [v]
    while path[-1] != u:
        path.append(previous[path[-1]])
    return distance[v], count[v], path[::-1]


def gap_count(circle, bundle, steps):
    """Number of gaps containing a full adjacent step."""
    where = {}
    gap = 0
    for edge in circle:
        if edge in bundle:
            gap = (gap+1) % len(bundle)
        else:
            where[edge] = gap
    assert gap == 0
    occupied = set()
    for step in steps:
        slots = {where[edge] for edge in step}
        if len(slots) == 1:
            occupied.update(slots)
    return len(occupied)


def analyze(word, signs):
    if sorted(word) != [i for i in range(len(signs)) for _ in (0, 1)]:
        raise ValueError("use consecutive names, each appearing twice")
    neg = [i for i, s in enumerate(signs) if s < 0]
    if not neg:
        raise ValueError("need a negative crossing")
    rows = flow["interlacement"](word)
    if not all(rows):
        raise ValueError("erase isolated rows first")
    label = rows[neg[0]]
    if any((row == label) != (s < 0) for row, s in zip(rows, signs)):
        raise ValueError("the negative crossings must constitute one entire label")

    rotation = circles(word)
    ends = defaultdict(list)
    for v, cycle in enumerate(rotation):
        for edge in cycle:
            ends[edge].append(v)
    g = (len(signs)+1-len(rotation))//2
    assert 2*g == len(flow["echelon"](rows)[0])

    parent = list(range(len(rotation)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for edge in neg[1:]:
        u, v = map(find, ends[edge])
        assert u != v
        parent[v] = u
    graph = {find(i): set() for i in range(len(rotation))}
    bundles = defaultdict(list)
    for i, s in enumerate(signs):
        if s > 0:
            u, v = sorted(map(find, ends[i]))
            assert u != v
            graph[u].add(v)
            graph[v].add(u)
            bundles[u, v].append(i)
    k, count, path = shortest(graph, *map(find, ends[neg[0]]))
    mu = len(bundles)-len(graph)+1
    assert mu >= 0
    order = g-len(neg)+k-1
    assert order % 2 == (g-1) % 2
    data = dict(genus=g, negatives=len(neg), distance=k, shortest_paths=count,
                simple_cycle_rank=mu, negative_order=order)
    # The terms avoiding the negative label start at genus g.
    if order != 0 or count != 1:
        return dict(data, result="Jones differs from one")

    route = [tuple(sorted(pair)) for pair in zip(path, path[1:])]
    steps = [bundles[pair] for pair in route]
    extra = set(bundles)-set(route)
    # Lift the path back to the original graph. At each vertex on the
    # cycle record the two incident sets of possible crossings.
    incident = defaultdict(list)
    for step in steps+[[i] for i in neg]:
        for v in ends[step[0]]:
            incident[v].append(step)
    assert all(len(options) == 2 for options in incident.values())
    gaps = []
    for pair in sorted(extra):
        group = bundles[pair]
        if len(group) < 2:
            continue
        common = set(ends[group[0]]).intersection(incident)
        assert len(common) <= 1
        q = 1
        if common:
            v, = common
            q = gap_count(rotation[v], group, incident[v])
        gaps.append(q)
    sizes = [len(step) for step in steps]
    beta = -mu-sum(n > 1 for n in sizes)+sum(1-q for q in gaps)
    second = beta+int(g == 1)
    return dict(data, step_sizes=sizes, gap_counts=gaps, coefficient_at_one=second,
                result="Jones differs from one" if second else "inconclusive")


def self_test():
    def compare(word, signs):
        data = analyze(word, signs)
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        e, g = data["negative_order"], data["genus"]
        assert min(poly) == min(e, g)
        assert poly[min(poly)] == int(e >= g) + int(e <= g)*data["shortest_paths"]
        if "coefficient_at_one" in data:
            assert poly.get(1, 0) == data["coefficient_at_one"]
        if data["result"] == "Jones differs from one":
            assert poly != {0: 1}
        return data, poly

    for w, braid in [(2, [-1, 1, 1]), (2, [-1]+[1]*6),
                     (3, [-1, 2]*2), (3, [-1, 2, -1, 2, 2, 2, 2, 2])]:
        word = flow["gauss_word"](w, braid)
        data, poly = compare(word, [1 if i > 0 else -1 for i in braid])
        assert poly == flow["direct"](w, braid)
    assert data["gap_counts"] == [2] and data["coefficient_at_one"] == -1

    # Two distinct length-three paths in the positive graph.
    theta = [0, 1, 2, 5, 4, 3, 6, 7, 8, 2, 1, 0, 3, 4, 5, 8, 7, 6]
    data, _ = compare(theta, [-1]*3+[1]*6)
    assert data["shortest_paths"] == 2

    # A single step with six choices. The two sides of the negative
    # string need not be adjacent in the input word.
    one = [0, 1, 2, 3, 4, 5, 6, 7, 8, 2, 1, 0, 3, 4, 5, 6, 7, 8]
    data, _ = compare(one, [-1]*3+[1]*6)
    assert data["step_sizes"] == [6] and data["coefficient_at_one"] == -1

    # Example from the note. Two additional bundles split both steps.
    exceptional = [0, 1, 2, 3, 4, 5, 8, 9, 10, 18, 17, 15, 16, 10, 11,
                   12, 13, 14, 5, 4, 3, 2, 1, 0, 6, 17, 18, 11, 12, 13,
                   14, 6, 7, 8, 9, 16, 15, 7]
    data, poly = compare(exceptional, [-1]*6+[1]*13)
    assert data["gap_counts"] == [0, 0] and data["result"] == "inconclusive"
    assert [poly.get(i, 0) for i in range(5)] == [1, 0, 0, 3, -8]
    print("Verified braid closures, two shortest paths, a parallel step and the genus-five exception.")


def command_line(analyze, self_test, description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--gauss", action="store_true")
    parser.add_argument("--mirror", action="store_true")
    parser.add_argument("diagram", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if not args.diagram:
        parser.print_help()
        return
    try:
        if args.gauss:
            word = [abs(x)-1 for x in args.diagram]
            values = {abs(x)-1: 1 if x > 0 else -1 for x in args.diagram}
            if sorted(values) != list(range(len(values))):
                parser.error("use consecutive crossing names from one")
            if any(values[i] != (1 if x > 0 else -1) for i, x in zip(word, args.diagram)):
                parser.error("both visits need the same writhe sign")
            signs = [values[i] for i in range(len(values))]
        else:
            width, *braid = args.diagram
            word = flow["gauss_word"](width, braid)
            signs = [1 if x > 0 else -1 for x in braid]
        print(json.dumps(analyze(word, [-s for s in signs] if args.mirror else signs), indent=2))
    except ValueError as err:
        parser.error(str(err))


if __name__ == "__main__":
    command_line(analyze, self_test, __doc__)
