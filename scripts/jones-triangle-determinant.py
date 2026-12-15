#!/usr/bin/env python3
"""Check determinant divisors and the fifth-order bound on trees of triangles.

See notes/jones-triangle-determinant.md. Use jones-sparse-cycles.py for
classical diagrams. Vertex indices for this file start at zero.
"""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
from runpy import run_path

# Rows indexed by parent r, columns by the number of marked children.
triangles = ((8, -35, -32), (8, -32, -7), (8, -5, 8))
bridges = ((0, 0), (0, -2), (0, -4))
first = {"A1": -143, "U1": -1055}


def loss(mark, h, a, b):
    """Vertex difference lambda in the proof of (5)."""
    interaction = 12*(h*h+a+b-(h+a-b)**2)
    if mark:
        parent = 20 if h == -2 else 12*h*h-3*h
        return parent+28*a+15*b-interaction
    return 48*a+24*b-interaction


def bounds(blocks, sets, x, three_e):
    """Use only the rooted tree and lengths, without computing the polynomial.

    'three_e' is 3*c5-19*c4. The tests below check the bounds in the
    induction whenever the determinant obstruction has not already applied.
    """
    root = x.index(3)
    r = [v-1 for v in x]
    assert set(r) <= {0, 1, 2} and r.count(2) == 1
    assert sum(len(s) == 3 for s in blocks) == r.count(1)+3
    lengths = Counter(e for s in sets for e in combinations(sorted(s), 2))
    triples = Counter(tuple(sorted(s)) for s in sets if len(s) == 3)
    # Store information about child branches at each vertex.
    branches = [[] for _ in x]
    divisors = set()

    def vertex(i, h):
        children = branches[i]
        a = sum(v == 1 for v, _, _ in children)
        b = sum(v == -1 for v, _, _ in children)
        slack = loss(r[i], h, a, b)
        assert slack >= 0
        total = sum(v for _, v, _ in children)-slack
        kinds = [s for _, _, s in children if s != "plain"]
        kind = "plain" if not kinds else "other"
        if kinds == ["mark"]:
            kind = "mark"
        if kinds == ["A1"]:
            kind = "A1"
        if not divisors:
            if h >= -1:
                assert total <= 0
            if h == -1:
                if r[i]:
                    assert total <= -15
                elif kinds:
                    assert total <= -16
            if h == 0 and kinds:
                assert total <= (-8 if r[i] else -24)
            if h == 1 and not r[i] and total > -8:
                assert kind in ("plain", "mark")
            if h == -2:
                if r[i]:
                    assert total <= -16
                else:
                    assert total <= 8 and (total <= 0 or kind == "A1")
        return total, kind

    for block in reversed(blocks):
        i = block[0]
        tri = int(len(block) == 3)
        w = sum(r[j] for j in block[1:])
        size = sum(lengths[e] for e in combinations(sorted(block), 2))
        size -= 2*triples[tuple(sorted(block))]
        score = (triangles if tri else bridges)[r[i]][w]
        kinds = []
        for j in block[1:]:
            subtotal, kind = vertex(j, tri-r[i]-w+r[j])
            score += subtotal
            kinds.append(kind)
        kind = "other"
        if size > 1:
            score -= 26 if tri else (44 if r[i]+w == 0 else 8)
        elif not tri:
            if kinds == ["plain"]:
                kind = "mark" if w else "plain"
            if not w and kinds == ["A1"]:
                kind = "U1"
        elif not w and set(kinds) <= {"plain", "mark"}:
            n = kinds.count("mark")
            kind = "A"+str(n)
            if n != 1:
                divisors.add(7 if not n else 37)
        branches[i].append((tri-w, score, kind))
    delta = sum(h for h, _, _ in branches[root])
    upper = -98+28*delta-12*delta**2+sum(v for _, v, _ in branches[root])
    assert three_e <= 3*upper
    types = Counter(kind for _, _, kind in branches[root])
    for kind, p in first.items():
        if types[kind] >= 2:
            divisors.add(abs(p))
    if not divisors:
        assert all(v <= 0 or (v <= 8 and kind in first) for _, v, kind in branches[root])
        assert upper <= -66
    return dict(bound=upper, divisors=sorted(divisors))


def self_test():
    tree = run_path(str(Path(__file__).with_name("jones-triangle-tree.py")))
    add, mul, shift = tree["add"], tree["mul"], tree["shift"]
    divide = tree["divide"]

    def site(d, count, pair):
        u, v = pair
        return mul({1: 1, 3: 1}, u), mul(shift({1: 1, 2: 1}, 2-2*d-count), v)

    def edge(pair, a):
        u, v = site(1, a, pair)
        if a:
            val = [tree["positive"]((u, v), a, i) for i in (0, 1)]
        else:
            val = [add(u, mul(tree["nonzero"], v)), add(u, shift(v, 0, -1))]
        return divide(val[0]), divide(shift(val[1], -2-a))

    def tri(left, right, a, b, c, k):
        u = site(2, a+c-k, left)
        v = site(2, b+c-k, right)
        vals = [tree["triangle_value"](u, v, a, b, c, k, i) for i in (0, 1)]
        return divide(divide(vals[0])), divide(divide(shift(vals[1], -4-a-b+k)))

    def pair(values):
        u, v = values
        assert sum(u.values()) == sum(v.values())
        return sum(u.values()), sum(i*a for i, a in add(v, shift(u, 0, -1)).items())

    plain = ({0: 1}, {0: 1})
    linear = ({}, {0: -1, 1: 1})
    mark = ({0: 1}, {2: 1})
    basis = (plain, linear)
    matrix = (((21, -56), (-10, 36)), ((-10, 36), (4, -16)))
    lengths = ((0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0), (1, 1, 1, 1))
    for a in range(2):
        assert edge(plain, a) == plain
        assert pair(edge(linear, a)) == (-2, 4)
        assert pair(edge(mark, a)) == (-3, 8)
    for i, left in enumerate(basis):
        for j, right in enumerate(basis):
            for spec in lengths:
                assert pair(tri(left, right, *spec)) == matrix[i][j]

    expected = [((21, -56), (133, -224)), ((-143, 456), (-1055, 1824)),
                ((925, -3256), (7437, -13024))]
    for n in range(3):
        value = tri(edge(mark, 0) if n else plain, edge(mark, 1) if n == 2 else plain, *lengths[0])
        assert (pair(value), pair(edge(value, 0))) == expected[n]
        assert gcd(*pair(value)) == [7, 1, 37][n]

    def check(edges, sets, x):
        poly = tree["polynomial"](edges, sets, x)
        fourth, fifth = tree["many"]["coefficients"](edges, sets, x)
        blocks = tree["rooted_blocks"](edges, len(x), x.index(3))
        data = bounds(blocks, sets, x, 3*fifth-19*fourth)
        tree["verify_divisors"](poly, data)
        # Reconstruct (3) at the root by varying its exponent. The
        # coefficient of the change in x is -4 times the product of p's.
        changed = x[:]
        changed[x.index(3)] += 1
        other = tree["polynomial"](edges, sets, changed)

        def at_minus_one(f):
            return sum(c*(-1 if i % 2 else 1) for i, c in f.items())
        return data, at_minus_one(poly), at_minus_one(poly)-at_minus_one(other)

    # Root with three bare triangles A0.
    edges = [e for j in (1, 3, 5) for e in combinations((0, j, j+1), 2)]
    sets = [(1, 2), (3, 4), (5, 6)]
    data, value, delta = check(edges, sets, [3]+[1]*6)
    assert data["divisors"] == [7]
    assert delta == 4*21**3 and value == -11*21**3+2*3*56*21**2
    # Three triangles with three pair labels, then two short branches.
    for extra, expected in [([0, 0], [143]), ([1, 1], [1055]), ([0, 1], [])]:
        es, labels, x = edges[:], edges[:], [3]+[1]*6
        for insert in extra:
            i = 0
            if insert:
                i = len(x)
                es.append((0, i))
                x.append(1)
            j = len(x)
            es.extend(combinations((i, j, j+1), 2))
            labels.append((j, j+1))
            es.append((j, j+2))
            x.extend((1, 1, 2))
        data, _, _ = check(es, labels, x)
        assert data["divisors"] == expected
    example = run_path(str(Path(__file__).with_name("jones-fifteen-triangles.py")))
    _, x, _, blocks, sets = example["construction"]()
    data, _, _ = check([e for block in blocks for e in combinations(block, 2)], sets, x)
    assert {7, 37} <= set(data["divisors"])
    print("Verified the cut pairs, the determinant divisors and the fifteen-triangle bound.")


if __name__ == "__main__":
    self_test()
