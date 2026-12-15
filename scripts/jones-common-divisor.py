#!/usr/bin/env python3
"""Test common divisors of signed interlacement totals on a classical knot.

Input a width and signed braid letters, or a signed Gauss word (--gauss).
Both visits to each crossing carry its writhe sign. The optional lengths
are odd signed twists in crossing order. No realizability test is made.
See notes/jones-common-divisor.md.
"""
import argparse
import json
from math import gcd
from pathlib import Path
from runpy import run_path

lift = run_path(str(Path(__file__).with_name("jones-checkerboard-lift.py")))
flow = lift["flow"]


def reduced_data(word, lengths):
    if any(m % 2 == 0 for m in lengths):
        raise ValueError("use odd signed lengths")
    if sorted(word) != [i for i in range(len(lengths)) for _ in (0, 1)]:
        raise ValueError("each crossing name must occur twice")
    while True:
        rows = flow["interlacement"](word)
        totals = {}
        for row, m in zip(rows, lengths):
            totals[row] = totals.get(row, 0)+m
        # A nonzero class keeps its total, so any internal cancellations
        # in that class can be deferred until the end.
        keep = [i for i, row in enumerate(rows) if row and totals[row]]
        if len(keep) == len(rows):
            return flow["binary_data"](word, lengths)
        names = {i: j for j, i in enumerate(keep)}
        word = [names[i] for i in word if i in names]
        lengths = [lengths[i] for i in keep]


def components(graph):
    unseen = set(range(len(graph)))
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        colors, queue = {start: 0}, [start]
        for i in queue:
            for j in sorted(graph[i]):
                if j in unseen:
                    colors[j] = 1-colors[i]
                    queue.append(j)
                    unseen.remove(j)
                if colors[i] == colors[j]:
                    raise ValueError("expected a bipartite graph")
        yield tuple(sorted(i for i in colors if colors[i] == k) for k in (0, 1))


def rank(rows):
    return len(flow["echelon"](rows)[0])


def odd_rank(graph, vertices):
    active = set(vertices)
    while True:
        single = {}
        for i in sorted(active):
            key = frozenset(graph[i] & active)
            if key:
                if key in single:
                    del single[key]
                else:
                    single[key] = i
        if len(single) == len(active):
            return rank([sum(1 << j for j in key) for key in single])//2
        active = set(single.values())


def trace_matrix(h, left, right):
    return [[a*sum(b*x*y for b, x, y in zip(right, row, other))
             for other in h] for a, row in zip(left, h)]


def power_traces(c, count):
    power = c
    cols = list(zip(*c))
    for j in range(1, count+1):
        yield sum(row[i] for i, row in enumerate(power))
        if j != count:
            power = [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in power]


def test_component(graph, signed, left, right, weights):
    d = gcd(*(weights[i] for i in left+right))
    a, b = ([weights[i]//d for i in side] for side in (left, right))
    h = [[signed[i].get(j, 0) for j in right] for i in left]
    r = rank([sum(1 << j for j, x in enumerate(row) if x) for row in h])
    info = dict(divisor=d, rank=r, left=a, right=b)
    if d == 1:
        return info
    odd = [i for i in left+right if (weights[i]//d) % 2]
    l = info["odd_rank"] = odd_rank(graph, odd)
    c = trace_matrix(h, a, b)
    # At most r nonzero eigenvalues. If the first r power sums vanish,
    # every power sum vanishes. Stop at the first obstruction.
    tests = []
    for j, tr in enumerate(power_traces(c, min(d-1, r)), 1):
        if tr:
            info["first_nonzero_trace"] = [j, tr]
            tests.append("trace")
            break
    if 0 < l <= d:
        tests.append("odd rank")
    if r <= min(4, d):
        tests.append("reliability")
    if d >= 3 and any(min(side)*max(side) > 0 for side in (a, b)):
        assert "trace" in tests
        tests.append("one sign")
    info["obstructions"] = tests
    return info


def pairing_graph(omega, totals):
    inverse = lift["binary_inverse"](omega)
    graph = [{j for j, y in enumerate(totals)
              if (flow["apply"](inverse, x) & y).bit_count() % 2} for x in totals]
    assert all(graph) and len({frozenset(row) for row in graph}) == len(graph)
    return graph


def analyze(word, lengths):
    omega, totals = reduced_data(word, lengths)
    b = len(omega)-rank(omega)
    info = dict(genus=len(omega)//2, opposite_circles=b+1)
    if not omega:
        return dict(info, result="unknot by erasure")
    d = gcd(*totals.values())
    if b:
        return dict(info, determinant_divisor=d**b,
                    result="Jones differs from one" if d > 1 else "inconclusive")
    graph = pairing_graph(omega, totals)
    signed = lift["sign_graph"](graph)
    parts = [test_component(graph, signed, left, right, list(totals.values()))
             for left, right in components(graph)]
    detected = any(part.get("obstructions") for part in parts)
    return dict(info, components=parts,
                result="Jones differs from one" if detected else "inconclusive")


def self_test():
    def compare(word, lengths):
        info = analyze(word, lengths)
        poly = flow["evaluate"](*flow["binary_data"](word, lengths))
        det = lift["minus_one"](poly)
        assert det % info.get("determinant_divisor", 1) == 0
        if info["result"] == "Jones differs from one":
            assert poly != {0: 1}
        if info["result"] == "unknot by erasure":
            assert poly == {0: 1}
        return info, det

    for w, k, d in [(3, 2, 1), (3, 4, 1), (3, 4, 3), (3, 5, 3), (4, 3, 3)]:
        word = flow["gauss_word"](w, list(range(1, w))*k)
        info, det = compare(word, [d]*(len(word)//2))
        if w == 4:
            assert info["determinant_divisor"] == 9
        elif w == 3 and k == 4 and d == 1:
            assert info["result"] == "inconclusive"
        else:
            assert info["result"] == "Jones differs from one"

    path = [0, 1, 2, 3, 1, 0, 4, 5, 3, 2, 6, 7, 5, 4, 8, 9, 7, 6, 9, 8]
    for d in (2, 4, 6):
        lengths = [z for m in (d, d, -d, d, d*(1-d*d)) for z in (1, m-1)]
        info, det = compare(path, lengths)
        part, = info["components"]
        assert det == 1 and part["first_nonzero_trace"] == [1, -d*d]
        assert part["odd_rank"] == 2

    # All edge products sum to zero. The second trace detects the path.
    lengths = [z for m in (4, 4, -4, 4, 4) for z in (1, m-1)]
    info, _ = compare(path, lengths)
    assert info["components"][0]["first_nonzero_trace"] == [2, 2]
    braid = flow["gauss_word"](3, [1, 2]*4)
    info, _ = compare(path+[10+i for i in braid], lengths+[1]*8)
    assert [p["divisor"] for p in info["components"]] == [4, 1]
    info, _ = compare(path, [1, -1]*5)
    assert info["result"] == "unknot by erasure"
    # Collapsing the two twins makes the other two vertices isolated.
    assert odd_rank([{1, 3}, {0, 2}, {1, 3}, {0, 2}], range(4)) == 0
    print("Verified braid and path examples, two trace orders, mixed divisors and erasures.")


def command_line(analyze, self_test, description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--gauss", action="store_true")
    parser.add_argument("--lengths", help="comma-separated odd signed lengths in crossing order")
    parser.add_argument("diagram", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if not args.diagram:
        parser.print_help()
        return
    if args.gauss:
        word = [abs(x)-1 for x in args.diagram]
        values = {abs(x)-1: 1 if x > 0 else -1 for x in args.diagram}
        if sorted(values) != list(range(len(values))):
            parser.error("use consecutive crossing names from one")
        if any(values[i] != (1 if x > 0 else -1) for i, x in zip(word, args.diagram)):
            parser.error("both visits need the same writhe sign")
        lengths = [values[i] for i in range(len(values))]
    else:
        width, *braid = args.diagram
        word = flow["gauss_word"](width, braid)
        lengths = [1 if x > 0 else -1 for x in braid]
    if args.lengths:
        lengths = list(map(int, args.lengths.split(",")))
    print(json.dumps(analyze(word, lengths), indent=2))


if __name__ == "__main__":
    command_line(analyze, self_test, __doc__)
