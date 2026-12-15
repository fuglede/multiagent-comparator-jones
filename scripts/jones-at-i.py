#!/usr/bin/env python3
"""Check Jones at i from the even crossing totals of a classical knot.

Input a braid width and signed generators or a signed Gauss word (--gauss).
Use exact block formulas when available and a short-cycle congruence otherwise.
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


def incidence(graph):
    """Return P for subdivisions of series-parallel graphs by two.

    On merging parallel edges the amount added to the expected nullity
    is the product of their parameters. Series reduction just multiplies.
    """
    start = next(iter(graph))
    color, queue = {start: 0}, [start]
    for i in queue:
        for j in graph[i]:
            if j not in color:
                color[j] = 1-color[i]
                queue.append(j)
    if any(len(graph[v]) != 2 for v in graph if color[v] == 1):
        if any(len(graph[v]) != 2 for v in graph if color[v] == 0):
            return None
        color = {v: 1-c for v, c in color.items()}
    reduced = {v: {} for v in graph if color[v] == 0}

    def insert(u, v, p):
        q = reduced[u].get(v, 0)
        reduced[u][v] = reduced[v][u] = p+q-p*q
        return p*q

    value = 0
    for v in graph:
        if color[v] == 1:
            value += insert(*graph[v], 2)
    queue = [v for v in reduced if len(reduced[v]) <= 2]
    for v in queue:
        if v not in reduced:
            continue
        edges = reduced.pop(v)
        for w in edges:
            del reduced[w][v]
        if len(edges) == 2:
            (x, p), (y, q) = edges.items()
            value += insert(x, y, p*q)
        queue.extend(w for w in edges if len(reduced[w]) <= 2)
    return None if reduced else value


def graph_value(graph):
    """K=P+|V|-|E|, with P additive under joining at vertices."""
    value = len(graph)-sum(map(len, graph.values()))//2
    for part in blocks(graph):
        p = parallel(part)
        if p is None:
            p = incidence(part)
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


def short_cycles(graph):
    """Count unoriented cycles shorter than 3/2 times the girth.

    Start from each vertex and count walks without immediate reversals.
    Stop as soon as the first return gives the needed cutoff. A forest
    has no return within the number of vertices.
    """
    limit = len(graph)
    closed = [0]*(limit+1)
    extension = [0]*(limit+1)
    for root in graph:
        prev, cur = {root: 1}, {v: 1 for v in graph[root]}
        length = 2
        while length <= limit and cur:
            nxt = {}
            for v, count in cur.items():
                for w in graph[v]:
                    nxt[w] = nxt.get(w, 0)+count
            for w, count in prev.items():
                bad = (len(graph[w])-(length > 2))*count
                if bad:
                    nxt[w] -= bad
                    if not nxt[w]:
                        del nxt[w]
            count = nxt.get(root, 0)
            if count:
                assert length % 2 == 0
                limit = min(limit, 3*length//2-1)
                closed[length] += count
                extension[length] += count*(len(graph[root])-2)
            prev, cur = cur, nxt
            length += 1
    cycles = {}
    tails = 0
    for length in range(4, limit+1, 2):
        tails += extension[length-2]
        count, rem = divmod(closed[length]-tails, 2*length)
        assert rem == 0 and count >= 0
        if count:
            cycles[length] = count
    return cycles


def congruence(graph):
    """Give the residue of the imaginary logarithmic derivative."""
    cycles = short_cycles(graph)
    girth = min(cycles)
    modulus = 2**(1+(3*girth+3)//4)
    target = sum(map(len, graph.values()))//2-sum(len(row) % 2 for row in graph.values())
    p = sum(n*2**(l//2) for l, n in cycles.items())
    return dict(cycles=cycles, modulus=modulus, residue=2*(p-target) % modulus)


def component(graph, weights, vertices):
    active = {i for i in vertices if weights[i] % 2}
    odd = {i: graph[i] & active for i in active}
    count = sum(map(len, odd.values()))//2
    real = 2*sum(weights[i] for i in vertices if len(graph[i] & active) % 2)
    data = dict(value=(-1)**count, real=real, imaginary=imaginary(odd))
    if data["imaginary"] is None:
        data["imaginary_mod"] = congruence(erase_twins(odd))
    return data


def analyze(word, lengths):
    omega, totals = base["reduced_data"](word, lengths)
    if not omega:
        return dict(result="unknot by erasure")
    if any(m % 2 for m in totals.values()):
        return dict(result="requires even totals after erasures")
    graph = base["pairing_graph"](omega, totals)
    weights = [m//2 for m in totals.values()]
    parts = [component(graph, weights, left+right) for left, right in base["components"](graph)]
    detected = any(p["value"] != 1 or p["real"] or p["imaginary"] or
                   p.get("imaginary_mod", {}).get("residue") for p in parts)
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
    exact = imaginary(graph)
    assert exact is None or exact == value*imag
    if short_cycles(graph):
        test = congruence(graph)
        assert value*imag % test["modulus"] == test["residue"]
    return value*imag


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
    for lengths in [[1, 3, 3], [3, 3, 3, 3], [1, 3, 5, 3], [2, 4, 4], [2, 4, 4, 4],
                    [2]*3, [3]*3, [4]*3, [5]*3]:
        graph = {0: set(), 1: set()}
        for l in lengths:
            path = [0]+list(range(len(graph), len(graph)+l-1))+[1]
            for i, j in zip(path, path[1:]):
                graph.setdefault(i, set()).add(j)
                graph.setdefault(j, set()).add(i)
        im = rank_check(graph)
        if len(set(lengths)) == 1 and len(lengths) == 3:
            g = lengths[0]
            assert short_cycles(graph) == {2*g: 3}
            assert im == 2*(3*2**g-(3*g-2))-congruence(graph)["modulus"]
        if lengths.count(2) <= 1:
            assert imaginary(graph) != 0
    # A triangulated pentagon. Three triangles and two quadrilaterals.
    edges = [(i, (i+1) % 5, 1) for i in range(5)]+[(0, 2, 1), (0, 3, -1)]
    word, signs = moments["polygon"](5, edges, 1)
    signs[4:6] = [1, -3]
    data = analyze(word, signs)
    part, = data["components"]
    assert part == dict(value=1, real=0, imaginary=24)
    assert data["result"] == "Jones differs from one"
    omega, totals = base["reduced_data"](word, signs)
    graph = dict(enumerate(base["pairing_graph"](omega, totals)))
    assert rank_check(graph) == 24
    assert congruence(graph) == dict(cycles={6: 3, 8: 2}, modulus=64, residue=24)
    # One triangle and a square. The two shortest cycles contribute
    # 8+16, their union contributes -32.
    edges = [(i, (i+1) % 5, 1) for i in range(5)]+[(0, 2, 1)]
    word, signs = moments["polygon"](5, edges, 1)
    omega, totals = base["reduced_data"](word, signs)
    graph = dict(enumerate(base["pairing_graph"](omega, totals)))
    assert incidence(graph) == -8 and rank_check(graph) == -36
    # A zigzag of t triangles. Attach pairs of leaves, keeping exactly
    # two odd vertices, until the imaginary derivative vanishes.
    for t in (4, 6, 8):
        edges = [(x, y) for x in range(t+2) for y in (x+1, x+2) if y < t+2]
        u, v, w = 1, 0, 2
        f = 2*(3*t+2-2*(-2)**t)//9
        for i in range((t-f)//2):
            a = t+2+2*i
            edges.extend([(u, a), (v, a), (w, a+1), (v, a+1)])
            u, v, w = w, a+1, v
        n = a+2
        graph = [set() for _ in range(n+len(edges))]
        for j, (x, y) in enumerate(edges, n):
            graph[j].update([x, y])
            graph[x].add(j)
            graph[y].add(j)
        assert [x for x in range(n) if len(graph[x]) % 2] == sorted([u, t])
        weights = [1]*len(graph)
        weights[u] = -1
        assert component(graph, weights, range(len(graph))) == dict(value=1, real=0, imaginary=0)
        assert sum(weights[x]+weights[y] for x, y in edges) > 0
    # Neither part of the cube has degree two. Use the congruence.
    cube = [{i ^ d for d in (1, 2, 4)} for i in range(8)]
    data = component(cube, [1]*8, range(8))
    assert data["imaginary"] is None
    assert data["imaginary_mod"] == dict(cycles={4: 6}, modulus=16, residue=8)
    rank_check(dict(enumerate(cube)))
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
    print("Verified the derivative at i, short cycles, parallel paths and polygon dissections.")


if __name__ == "__main__":
    base["command_line"](analyze, self_test, __doc__)
