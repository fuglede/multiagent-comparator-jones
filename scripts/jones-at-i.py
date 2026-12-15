#!/usr/bin/env python3
"""Check Jones at i from the even crossing totals of a classical knot.

Input a braid width and signed generators or a signed Gauss word (--gauss).
The imaginary derivative test recognizes blocks made from paths and squares.
See notes/jones-at-i.md.
"""
from math import prod
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("jones-common-divisor.py")))


def edge(i, j):
    return min(i, j), max(i, j)


def cactus(graph, marked):
    """Split a spanning forest into fundamental cycles. Require edge disjointness."""
    parent, depth, extra = {}, {}, set()
    count = 0
    for root in graph:
        if root in parent:
            continue
        count += 1
        parent[root], depth[root] = root, 0
        queue = [root]
        for x in queue:
            for y in graph[x]:
                if y not in parent:
                    parent[y], depth[y] = x, depth[x]+1
                    queue.append(y)
                elif y != parent[x] and x != parent[y]:
                    extra.add(edge(x, y))
    used = set()
    total = count+3*len(marked)
    for x, y in extra:
        cycle = {edge(x, y)}
        while x != y:
            if depth[x] < depth[y]:
                x, y = y, x
            cycle.add(edge(x, parent[x]))
            x = parent[x]
        if used & cycle:
            return None
        used.update(cycle)
        assert len(cycle) % 2 == 0
        total += (-1)**len(cycle & marked)*2**(len(cycle)//2)-1
    return total


def square_value(graph):
    """Return K for a recognized graph. A failed recognition gives no bound."""
    direct = cactus(graph, set())
    if direct is not None:
        return direct
    reduced = {i: row.copy() for i, row in graph.items()}
    protected, marked = set(), set()
    for x in graph:
        if x in protected or x not in reduced or len(reduced[x]) != 2:
            continue
        for y in list(reduced[x]):
            if y in protected or len(reduced[y]) != 2:
                continue
            u, = reduced[x]-{y}
            v, = reduced[y]-{x}
            if v not in reduced[u] or edge(u, v) in marked:
                continue
            marked.add(edge(u, v))
            protected.update([u, v])
            reduced[u].remove(x)
            reduced[v].remove(y)
            del reduced[x], reduced[y]
            break
    return cactus(reduced, marked)


def parallel(graph):
    """Return P for a single edge, a cycle or parallel paths."""
    if len(graph) == 2:
        return 0
    ends = [i for i in graph if len(graph[i]) != 2]
    if not ends:
        return 2**(len(graph)//2)
    if len(ends) != 2:
        return None
    u, v = ends
    lengths = []
    for start in graph[u]:
        i, j, length = u, start, 1
        while j != u and j != v:
            nxt, = graph[j]-{i}
            i, j, length = j, nxt, length+1
        if j != v:
            return None
        lengths.append(length)
    parity = lengths[0] % 2
    assert all(l % 2 == parity for l in lengths)
    factors = [2**((l+1)//2) for l in lengths]
    return (prod(1-x for x in factors)-1+sum(factors))//(1+parity)


def blocks(graph):
    """Fundamental cycles generate the equivalence relation on edges of a block."""
    parent, depth, extra, leader = {}, {}, set(), {}
    for root in graph:
        if root in parent:
            continue
        queue = [root]
        parent[root], depth[root] = root, 0
        for i in queue:
            for j in graph[i]:
                e = edge(i, j)
                leader[e] = e
                if j not in parent:
                    parent[j], depth[j] = i, depth[i]+1
                    queue.append(j)
                elif j != parent[i] and i != parent[j]:
                    extra.add(e)

    def find(e):
        while leader[e] != e:
            leader[e] = leader[leader[e]]
            e = leader[e]
        return e

    for e in extra:
        x, y = e
        while x != y:
            if depth[x] < depth[y]:
                x, y = y, x
            leader[find(edge(x, parent[x]))] = find(e)
            x = parent[x]
    parts = {}
    for x, y in leader:
        part = parts.setdefault(find((x, y)), {})
        part.setdefault(x, set()).add(y)
        part.setdefault(y, set()).add(x)
    return parts.values()


def graph_value(graph):
    """K=P+|V|-|E|, with P additive under joining at vertices."""
    value = len(graph)-sum(map(len, graph.values()))//2
    for part in blocks(graph):
        p = parallel(part)
        if p is None:
            k = square_value(part)
            if k is None:
                return None
            p = k+sum(map(len, part.values()))//2-len(part)
        value += p
    return value


def erase_twins(graph):
    while True:
        keep = {}
        for v, neighbors in graph.items():
            key = frozenset(neighbors)
            if key:
                if key in keep:
                    del keep[key]
                else:
                    keep[key] = v
        if len(keep) == len(graph):
            return graph
        active = set(keep.values())
        graph = {v: graph[v] & active for v in active}


def imaginary(graph):
    for candidate in (graph, erase_twins(graph)):
        k = graph_value(candidate)
        if k is not None:
            return 2*(k-sum(len(row) % 2 == 0 for row in candidate.values()))
    return None


def component(graph, weights, vertices):
    active = {i for i in vertices if weights[i] % 2}
    odd = {i: graph[i] & active for i in active}
    count = sum(map(len, odd.values()))//2
    real = 2*sum(weights[i] for i in vertices if len(graph[i] & active) % 2)
    return dict(value=(-1)**count, real=real, imaginary=imaginary(odd))


def analyze(word, lengths):
    omega, totals = base["reduced_data"](word, lengths)
    if not omega:
        return dict(result="unknot by erasure")
    if any(m % 2 for m in totals.values()):
        return dict(result="requires even totals after erasures")
    graph = base["pairing_graph"](omega, totals)
    weights = [m//2 for m in totals.values()]
    parts = [component(graph, weights, left+right) for left, right in base["components"](graph)]
    detected = any(p["value"] != 1 or p["real"] or p["imaginary"] for p in parts)
    return dict(components=parts, result="Jones differs from one" if detected else "inconclusive")


def rank_check(graph):
    """Independent small-graph test, using the defining subset sum directly."""
    order = list(graph)
    rows = [sum(1 << i for i, x in enumerate(order) if x in graph[y]) for y in order]
    value = imag = 0
    for mask in range(1 << len(rows)):
        r = base["rank"]([x & mask for j, x in enumerate(rows) if mask >> j & 1])//2
        term = (-1)**(len(rows)-mask.bit_count())*2**(mask.bit_count()-r)
        value += term
        imag -= r*term
    assert value == (-1)**(sum(map(len, graph.values()))//2)
    assert imaginary(graph) == value*imag


def self_test():
    cycle = run_path(str(Path(__file__).with_name("jones-cycle-squares.py")))
    moments = run_path(str(Path(__file__).with_name("jones-four-moments.py")))

    def compare(word, signs, poly):
        parts = analyze(word, signs)["components"]
        value, re, im = 1, 0, 0
        for part in parts:
            value *= part["value"]
            re += part["real"]
            im += part["imaginary"]
        coeffs = [sum(v for e, v in poly.items() if e % 4 == j) for j in range(4)]
        deriv = [sum(e*v for e, v in poly.items() if e % 4 == j) for j in range(4)]
        assert value == coeffs[0]-coeffs[2] and coeffs[1] == coeffs[3]
        assert value*re == deriv[0]-deriv[2] and value*im == deriv[1]-deriv[3]
        return im

    for n in (4, 6, 8, 10):
        graph = {i: {(i+1) % n, (i-1) % n} for i in range(n)}
        rank_check(graph)
        graph[0].remove(n-1)
        graph[n-1].remove(0)
        rank_check(graph)
    # Two cycles meeting at one vertex, an attached square and a leaf.
    graph = {i: set() for i in range(12)}
    for path in [[0, 1, 2, 3, 0], [0, 4, 5, 6, 7, 8, 0], [4, 9, 10, 5], [6, 11]]:
        for i, j in zip(path, path[1:]):
            graph[i].add(j)
            graph[j].add(i)
    rank_check(graph)
    for lengths in [[1, 3, 3], [3, 3, 3, 3], [1, 3, 5, 3], [2, 2, 2], [2, 4, 4], [2, 4, 4, 4]]:
        graph = {0: set(), 1: set()}
        for l in lengths:
            path = [0]+list(range(len(graph), len(graph)+l-1))+[1]
            for i, j in zip(path, path[1:]):
                graph.setdefault(i, set()).add(j)
                graph.setdefault(j, set()).add(i)
        rank_check(graph)
        if lengths.count(2) <= 1:
            assert imaginary(graph) != 0
    chords = cycle["sq"]["cycle"](list(range(8)))
    for weights in [[1]*8, [-1, 2, 1, 1]*2, [1, 1, 3, -1, 2, 3, 2, 1]]:
        word, signs = moments["twist_word"](chords, weights)
        compare(word, signs, base["flow"]["evaluate"](*base["flow"]["binary_data"](word, signs)))
    for triples in [[(1, -2, -2)]*4, [(1, -2, -2)]*6, [(1, -1, -1)]*6,
                    [(3, 1, 1), (1, -1, 2), (2, 3, -2), (3, 2, -1)],
                    [(1, 2, 1), (-3, 1, 2), (-1, -1, 2)]*2,
                    [(1, -1, 2), (3, 1, 1), (-1, -1, -3), (1, 3, 1)]*3]:
        im = compare(*cycle["diagram"](triples), cycle["evaluate"](triples))
        r = len(triples)
        if all(n % 2 for n, p, q in triples):
            assert abs(im) >= 2**(r//2+1)-2*r
    print("Verified the derivative at i on trees, cycles, parallel paths, squares and twist diagrams.")


if __name__ == "__main__":
    base["command_line"](analyze, self_test, __doc__)
