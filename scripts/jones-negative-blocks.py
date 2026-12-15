#!/usr/bin/env python3
"""Check negative classes in distinct cyclic blocks of a Seifert graph.

Use a knot braid or signed Gauss word (--gauss). The input is assumed
classical, with isolated and opposite equal rows already erased.
See notes/jones-negative-blocks.md.
"""
from collections import defaultdict, deque
from pathlib import Path
from runpy import run_path

single = run_path(str(Path(__file__).with_name("jones-one-negative-class.py")))
base = run_path(str(Path(__file__).with_name("jones-common-divisor.py")))
flow, lift = base["flow"], base["lift"]


def blocks(rows):
    """Matroid components via the fundamental circuits of a column basis."""
    indices = flow["echelon"](rows)[0]
    inverse = lift["binary_inverse"]([flow["restrict"](rows[j], indices) for j in indices])
    graph = [set() for _ in rows]
    for i, row in enumerate(rows):
        bits = flow["apply"](inverse, flow["restrict"](row, indices))
        for k, j in enumerate(indices):
            if bits >> k & 1:
                graph[i].add(j)
                graph[j].add(i)
    unseen = set(range(len(rows)))
    while unseen:
        part = [min(unseen)]
        unseen.remove(part[0])
        for i in part:
            for j in sorted(graph[i] & unseen):
                unseen.remove(j)
                part.append(j)
        yield sorted(part)


def distances(graph, start):
    distance = {start: 0}
    queue = deque([start])
    while queue:
        v = queue.popleft()
        for w in graph[v]:
            if w not in distance:
                queue.append(w)
                distance[w] = distance[v]+1
    return distance


def routes(edges, negative, ends):
    """Distances and all possible local pairs, using the shortest path DAG."""
    parent = {v: v for i in edges for v in ends[i]}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for j in negative[1:]:
        v, w = map(find, ends[j])
        assert v != w
        parent[w] = v
    graph = {find(v): set() for v in parent}
    bundles = defaultdict(list)
    neg = set(negative)
    for i in edges:
        if i not in neg:
            x, y = sorted(map(find, ends[i]))
            assert x != y
            bundles[x, y].append(i)
            graph[x].add(y)
            graph[y].add(x)
    u, v = map(find, ends[negative[0]])
    k, count, _ = single["shortest"](graph, u, v)
    forward, backward = distances(graph, u), distances(graph, v)
    fixed, incoming, outgoing = defaultdict(list), defaultdict(list), defaultdict(list)
    for i in negative:
        for x in ends[i]:
            fixed[x].append(i)
    multiple = False
    for (x, y), bundle in bundles.items():
        if forward[x] > forward[y]:
            x, y = y, x
        if forward[x]+1+backward[y] != k:
            continue
        multiple |= len(bundle) > 1
        for i in bundle:
            tail, head = ends[i]
            if find(tail) == y:
                tail, head = head, tail
            incoming[head].append(i)
            outgoing[tail].append(i)
    pairs = {}
    for vertex in set(fixed) | set(incoming) | set(outgoing):
        a, b, c = fixed[vertex], incoming[vertex], outgoing[vertex]
        if len(a) == 2:
            assert not b and not c
            pairs[vertex] = [tuple(a)]
        elif len(a) == 1:
            pairs[vertex] = [(a[0], y) for y in b+c]
        else:
            pairs[vertex] = [(x, y) for x in b for y in c]
        assert pairs[vertex]
    return k, count, multiple, pairs


def compatible(pairs, previous, order):
    for v in pairs:
        idx = order[v]
        for x, y in pairs[v]:
            lo, hi = sorted((idx[x], idx[y]))
            for a, b in previous[v]:
                if (lo < idx[a] < hi) != (lo < idx[b] < hi):
                    return False
    return True


def analyze(word, signs):
    if sorted(word) != [i for i in range(len(signs)) for _ in (0, 1)]:
        raise ValueError("use consecutive names, each appearing twice")
    rows = flow["interlacement"](word)
    if not all(rows) or not rows:
        raise ValueError("use a nonempty diagram without isolated crossings")
    if len(set(zip(rows, signs))) != len(set(rows)):
        raise ValueError("erase opposite equal rows first")
    rotation = single["circles"](word)
    order = [{edge: i for i, edge in enumerate(row)} for row in rotation]
    ends = defaultdict(list)
    for v, cycle in enumerate(rotation):
        for edge in cycle:
            ends[edge].append(v)
    g = (len(signs)+1-len(rotation))//2
    data = dict(genus=g, blocks=[], result="inconclusive")
    selected = defaultdict(list)
    trivalent = defaultdict(int)
    low, leading, active, equal = g, 1, 0, 0
    boundary_unique = True
    minimum = None
    for part in blocks(rows):
        neg = [j for j in part if signs[j] < 0]
        if not neg:
            continue
        if len({rows[i] for i in neg}) != 1:
            return dict(data, reason="two negative labels in one block")
        k, count, multiple, pairs = routes(part, neg, ends)
        b = len(neg)
        assert (b-k) % 2 == 0
        data["blocks"].append(dict(negative_crossings=b, distance=k,
                                   vertex_paths=count, parallel_choice=multiple))
        if b < k:
            if k-b == 2 and (count != 1 or multiple):
                boundary_unique = False
            continue
        if not compatible(pairs, selected, order):
            return dict(data, reason="alternating shortest cycles")
        for v in pairs:
            selected[v].extend(pairs[v])
        for v in {x for edge in part for x in ends[edge]}:
            if sum(v in ends[e] for e in part) == 3:
                trivalent[v] += 1
        low += k-b-1
        leading *= count
        active += 1
        equal += int(b == k)
        minimum = b if minimum is None else min(b, minimum)
        if multiple:
            boundary_unique = False
    data.update(order=low, leading=leading, active=active)
    verdict = "Jones differs from one"
    if low or leading != 1:
        return dict(data, result=verdict, reason="lowest term")
    if not boundary_unique:
        return dict(data, reason="extra shortest choices for second coefficient")
    data["next_at_most"] = equal-active
    if equal < active:
        return dict(data, result=verdict, reason="second coefficient")
    assert g == active and minimum is not None
    if minimum >= 2 and max(trivalent.values(), default=0) <= 3:
        return dict(data, result=verdict, reason="path determinant",
                    determinant_bound=(active+1)**2)
    return dict(data, reason="remaining theta case")


def theta_chain(g):
    """The even-genus sharpness family, in oriented Seifert circle order."""
    rotation = [[0, 2, 4]]
    for i in range(g):
        r = 8*i
        rotation += [[r+j, r+j+1] for j in (0, 2, 4, 5, 6)]
        if i+1 < g:
            rotation.append([r+3, r+12, r+1, r+8, r+7, r+10])
        else:
            rotation.append([r+3, r+1, r+7])
    # At a crossing follow the cyclic successor on the other circle.
    incidence, successor = defaultdict(list), {}
    for i, cycle in enumerate(rotation):
        for j, edge in enumerate(cycle):
            incidence[edge].append(i)
            successor[i, edge] = cycle[(j+1) % len(cycle)]
    state = (0, 0)
    word = []
    while True:
        i, edge = state
        word.append(edge)
        k = sum(incidence[edge])-i
        state = (k, successor[k, edge])
        if state == (0, 0):
            break
    assert len(word) == 16*g
    return word, ([-1]*2+[1]*6)*g


def self_test():
    def compare(word, signs):
        info = analyze(word, signs)
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        if "order" in info:
            assert min(poly) == info["order"] and poly[min(poly)] == info["leading"]
        if "next_at_most" in info:
            assert poly.get(1, 0) <= info["next_at_most"]
        if info["result"] == "Jones differs from one":
            assert poly != {0: 1}
        return info, poly

    for g in (2, 4, 6, 8):
        word, signs = theta_chain(g)
        info = analyze(word, signs)
        assert info["determinant_bound"] == (g+1)**2
        m = lift["matrix"](*lift["lift"](word, signs))
        assert abs(lift["determinant"](m)) == (g+1)**2
        if g == 2:
            _, poly = compare(word, signs)
            assert lift["minus_one"](poly) == 9
            assert min(poly) == 0 and poly[0] == 1 and 1 not in poly
            signs[0:4] = [1, 1, -1, -1]
            _, poly = compare(word, signs)
            assert lift["minus_one"](poly) == 25

    # A nonempty negative cycle with a positive block attached.
    braid = [-1, 2, -1, 2, 2, 2, 2, 2]
    single_word = flow["gauss_word"](3, braid)
    signs = [1 if i > 0 else -1 for i in braid]
    info, _ = compare(single_word, signs)
    assert info["reason"] == "second coefficient" and info["next_at_most"] == -1
    # A connected sum gives two disjoint negative cycles.
    info, _ = compare(single_word+[8+i for i in single_word], signs*2)
    assert info["next_at_most"] == -2
    # Several shortest paths. The two negative labels have disjoint blocks.
    w = [0, 1, 2, 5, 4, 3, 6, 7, 8, 2, 1, 0, 3, 4, 5, 8, 7, 6]
    info, _ = compare(w+[9+i for i in w], ([-1]*3+[1]*6)*2)
    assert info["leading"] == 4 and info["order"] == 0
    # The two alternating turns cannot be treated as compatible.
    info, _ = compare(flow["gauss_word"](3, [1, 2]*2), [-1]*4)
    assert info["reason"] == "alternating shortest cycles"
    print("Verified the coefficient tests and sharp determinants for genera 2, 4, 6 and 8.")


if __name__ == "__main__":
    single["command_line"](analyze, self_test, __doc__)
