#!/usr/bin/env python3
"""Graph elimination, fifth-order terms and full color sum on partial 2-trees.

See notes/jones-partial-two-trees.md and notes/jones-two-tree-blocks.md.
The test cases are in jones-partial-two-trees.py.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path

flow = run_path(str(Path(__file__).with_name("jones-seifert-flow.py")))
add, shift, mul = flow["add"], flow["shift"], flow["mul"]
q = flow["loop_squared"]


def elimination(graph):
    """Return a width-two elimination order with the remaining neighbors."""
    ns = [s.copy() for s in graph]
    todo = [i for i, row in enumerate(ns) if len(row) <= 2]
    order = []
    removed = set()
    while todo:
        i = todo.pop()
        if i in removed:
            continue
        removed.add(i)
        ends = tuple(sorted(ns[i]))
        order.append((i, ends))
        for v in ends:
            ns[v].remove(i)
            ns[v].update(j for j in ends if j != v)
            if len(ns[v]) <= 2:
                todo.append(v)
    return order if len(order) == len(ns) else None


def locally_forest(graph):
    """Test whether every open neighborhood induces a forest."""
    for row in graph:
        if len(row) < 3:
            continue
        unseen = set(row)
        while unseen:
            stack = [(unseen.pop(), None)]
            while stack:
                v, parent = stack.pop()
                for u in row & graph[v]:
                    if u == parent:
                        continue
                    if u not in unseen:
                        return False
                    unseen.remove(u)
                    stack.append((u, v))
    return True


def five_vertex_terms(ns, pentagons):
    """Two-connected selections on five vertices of a K4-free graph."""
    value = 0
    for ring in pentagons:
        chords = sum(ring[i-2] in ns[v] for i, v in enumerate(ring))
        # A wheel with four rim vertices has four spanning pentagons
        # with three chords and two pairs with three common neighbors.
        value += (30, -6, -18, -18)[chords]
    # The two possible types with no spanning pentagon have centers
    # with at least three common neighbors. A K2,3 with a single
    # additional edge between leaves has two spanning pentagons.
    for i, row in enumerate(ns):
        if len(row) < 3:
            continue
        for j in range(i+1, len(ns)):
            if len(ns[j]) >= 3:
                value -= (36 if j in row else 60)*comb(len(row & ns[j]), 3)
    return value


def pair_type(u, v, opposite):
    if not u or not v:
        return int(bool(v))+2*int(bool(u))
    if opposite:
        return 3+((u & v).bit_count() % 2)
    return 3+int(u != v)


@lru_cache(None)
def counts(left, right, triple):
    """The number of choices of an eliminated color in each class is affine in q."""
    if triple:
        assert not left and not right
    a, b = (2, 1) if left != right else (1, 2)
    rows = []
    for u, v in [(0, 0), (0, 1), (1, 0), (1, a), (1, b)]:
        def measure(size):
            return Counter((int(bool(z)), pair_type(u, z, left), pair_type(v, z, right),
                            int(triple and bool(u ^ v ^ z))) for z in range(size))
        small, large = measure(8), measure(16)
        row = []
        for key in small.keys() | large.keys():
            slope = Fraction(large[key]-small[key], 8)
            row.append((*key, add({0: small[key]-8*slope}, shift(q, 0, slope))))
        rows.append(row)
    return rows


def polynomial(edges, sets, x):
    """Return V(t) on a partial 2-tree with clique labels.

    Vertices index x, edges are pairs i < j, and sets is a list of
    pair/triple tuples or a Counter of their signed multiplicities.
    Each covered edge has odd total multiplicity. Covered edges must
    preserve a binary side assignment and uncovered edges reverse it.
    """
    ns = [set() for _ in x]
    for i, j in edges:
        assert i < j
        ns[i].add(j)
        ns[j].add(i)
    order = elimination(ns)
    if order is None:
        raise ValueError("the graph on pairs has a K4 minor")
    labels = Counter()
    for s, m in Counter(sets).items():
        assert len(s) in (2, 3)
        labels[tuple(sorted(s))] += m
    incidence = Counter()
    together = Counter()
    for s, m in labels.items():
        for i in s:
            incidence[i] += m
        for e in combinations(s, 2):
            together[e] += m
    assert set(together) <= set(edges) and all(j % 2 for j in together.values())
    side = {}
    for i in range(len(x)):
        if i in side:
            continue
        side[i] = 0
        stack = [i]
        while stack:
            j = stack.pop()
            for k in ns[j]:
                bit = side[j] ^ int(not together[tuple(sorted((j, k)))])
                if k not in side:
                    stack.append(k)
                    side[k] = bit
                assert side[k] == bit
    # Clear one X-1 per site. The values of a pair factor refer to
    # (0,0), (0,*), (*,0), equal/orthogonal and distinct/nonorthogonal.
    sites = [({1: 1, 3: 1}, shift({1: 1, 2: 1}, 2*v-2*len(ns[i])-incidence[i]))
             for i, v in enumerate(x)]
    one = {0: 1}
    pair = {}
    for i, j in edges:
        m = labels[i, j]
        if side[i] != side[j]:
            pair[i, j] = (one, one, one, one, {0: -1})
        else:
            pair[i, j] = (one, {m: 1}, {m: 1}, one, {m: 1})

    def toward(k, i):
        if k < i:
            return pair.pop((k, i))
        o, u, v, a, b = pair.pop((i, k))
        return o, v, u, a, b

    out = one
    for i, ends in order:
        u, v = sites[i]
        if not ends:
            out = mul(out, add(u, mul(add(q, {0: -1}), v)))
        elif len(ends) == 1:
            j, = ends
            A = toward(j, i)
            sums = []
            for color in (0, 1):
                # Sum at i via the same table with one boundary fixed at zero.
                row = counts(side[i] != side[j], False, False)[2*color]
                total = {}
                for z, a, _, _, mult in row:
                    total = add(total, mul(mult, mul(A[a], sites[i][z])))
                sums.append(mul(sites[j][color], total))
            sites[j] = tuple(sums)
        else:
            j, k = ends
            A, B = toward(j, i), toward(k, i)
            old = pair.get((j, k), (one,)*5)
            m = labels[tuple(sorted((i, j, k)))]
            rows = counts(side[i] != side[j], side[i] != side[k], bool(m))
            updated = []
            for row, factor in zip(rows, old, strict=True):
                total = {}
                for z, a, b, test, mult in row:
                    term = mul(mul(mult, sites[i][z]), mul(A[a], B[b]))
                    total = add(total, shift(term, test*m))
                updated.append(mul(factor, total))
            pair[j, k] = tuple(updated)
    assert not pair
    for _ in x:
        carry = 0
        quotient = {}
        for j in range(max(out), min(out)-1, -1):
            carry += out.get(j, 0)
            if carry:
                quotient[j-1] = carry
        assert not carry
        out = quotient
    assert all(int(v) == v for v in out.values())
    return {i: int(-v if i % 2 else v) for i, v in out.items() if v}
