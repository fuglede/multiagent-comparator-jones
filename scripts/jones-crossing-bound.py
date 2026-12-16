#!/usr/bin/env python3
"""Check the tree formula and edge drawings in jones-crossing-bound.md.

Each example specifies triples of incoming slopes. Recover the gluing
maps from their two bases, then compute the closed bracket independently
with raw Laurent polynomials in A. No knot enumeration or external packages.
"""
from pathlib import Path
from math import prod
from itertools import combinations
from runpy import run_path

raw = run_path(str(Path(__file__).with_name("tangle-second-order.py")))
shift, join, measure, zero = (raw[name] for name in ("shift", "join", "measure", "ZERO"))

I = (1, 0, 0, 1)
S = (0, 1, -1, 0)
T = (1, 0, 1, 1)
D = (1, 0, 0, -1)


def mm(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def det(x):
    a, b, c, d = x
    return a*d-b*c


def inv(x):
    a, b, c, d = x
    assert det(x) == 1
    return d, -b, -c, a


def apply(x, tangle):
    """Apply a determinant-one matrix by the column subtraction proof."""
    maximum = max(map(abs, x))
    moves = ((T, 1, False), (inv(T), -1, False),
             (mm(S, mm(T, inv(S))), 1, True),
             (mm(S, mm(inv(T), inv(S))), -1, True))
    original = x
    used, action = 0, I
    while sum(map(abs, x)) > 2:
        # Reduce the larger column. Merely decreasing the sum of
        # entries could replace the smaller column by a difference.
        step, sign, rotate = min(moves, key=lambda a: sum(map(abs, mm(x, inv(a[0])))))
        smaller = mm(x, inv(step))
        assert sum(map(abs, smaller)) < sum(map(abs, x))
        x = smaller
        if rotate:
            tangle = shift(tangle[::-1], sign)[::-1]
        else:
            tangle = shift(tangle, sign)
        action = mm(step, action)
        used += 1
    assert det(x) == 1 and used <= maximum and mm(x, action) == original
    return (tangle[::-1] if x[1] else tangle), used


def rational(q, p):
    if q == 0:
        assert abs(p) == 1
        return zero[::-1], 0
    if q < 0:
        q, p = -q, -p
    k = (abs(p)//q) * (1 if p >= 0 else -1)
    r = p-k*q
    if r:
        t, n = rational(r, -q)
        return shift(t[::-1], k), n+abs(k)
    assert q == 1
    return shift(zero, k), abs(k)


def bases(vertex, i):
    (q, p), (a, b), (c, d) = (vertex[(i+j) % 3] for j in range(3))
    u, v = a*c, b*c+d*a
    assert abs(q*v+p*u) == 1
    x = q, u, p, -v
    y = u, q, v, -p
    assert max(map(abs, x+y)) <= max(q, u)
    return tuple(m if det(m) == 1 else mm(m, D) for m in (x, y))


def atom(vertex, i):
    a, b = [vertex[(i+j) % 3][0] for j in (1, 2)]
    numerator = (a*a-1)*(b*b-1)
    assert numerator == 0 or numerator >= 24 and numerator % 2 == 0
    return numerator//2


def check(name, vertices, edges):
    # Edge tuples are vertex, slot, vertex, slot, numbered from zero.
    adj = [{} for _ in vertices]
    for v, i, w, j in edges:
        assert i not in adj[v] and j not in adj[w]
        adj[v][i] = (w, j)
        adj[w][j] = (v, i)
    assert len(edges) == len(vertices)-1

    def draw(v, outside=None):
        pieces, cost = [], 0
        for i in range(3):
            if i == outside:
                continue
            if i in adj[v]:
                w, j = adj[v][i]
                x = bases(vertices[v], i)[0]
                y = bases(vertices[w], j)[1]
                piece, n = draw(w, j)
                piece, a = apply(inv(y), piece)
                piece, b = apply(x, piece)
                cost += n+a+b
            else:
                q, p = vertices[v][i]
                piece, n = rational(q, p)
                assert q >= 2 and n <= q
                cost += n
            pieces.append(piece)
        if outside is not None:
            return join(*pieces), cost
        return measure(*pieces), cost

    def path(v, target, prev=None):
        if v == target:
            return [v]
        for w, _ in adj[v].values():
            if w != prev:
                tail = path(w, target, v)
                if tail:
                    return [v]+tail

    def slot(v, w):
        return next(i for i, (neighbor, _) in adj[v].items() if neighbor == w)

    def weight(route):
        x, y = route[0], route[-1]
        ends = atom(vertices[x], slot(x, route[1])) * atom(vertices[y], slot(y, route[-2]))
        return 2*ends*prod(vertices[v][3-slot(v, a)-slot(v, b)][0]**2
                           for a, v, b in zip(route, route[1:], route[2:]))

    local = bound = 0
    for v, vertex in enumerate(vertices):
        d2, k = measure(*(rational(*u)[0] for u in vertex))
        assert d2 == 1 and k >= 0
        local += k
        for i, (q, _) in enumerate(vertex):
            bound += max(map(abs, bases(vertex, i)[0])) if i in adj[v] else q

    correction = sum(weight(path(x, y)) for x, y in combinations(range(len(vertices)), 2))
    # Reroot to check both directions of every gluing.
    for root in {0, len(vertices)-1}:
        (d2, k), cost = draw(root)
        assert (d2, k) == (1, local+correction), (name, root, k, local, correction)
        assert cost <= bound and 24*bound <= 5*k
    print(f"{name}: kappa = {local} + {correction}, drawing <= {bound} crossings")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    p = ((2, -1), (3, 1), (5, 1))
    r = ((2, -1), (3, 1), (7, 1))
    a = ((2, -1), (3, 2), (1, 0))
    b = ((3, 1), (5, -2), (1, 0))
    u = ((1, 1), (1, 0), (1, 0))
    z = ((0, 1), (1, 0), (1, 0))
    m = ((3, 1), (1, 0), (1, 0))
    check("sharp", [p], [])
    check("two ends", [a, a], [(0, 2, 1, 2)])
    check("opposite signs", [p, r], [(0, 0, 1, 2)])
    star = [(0, 0, 1, 2), (0, 1, 2, 2), (0, 2, 3, 2)]
    check("unit denominators", [u, a, b, a], star)
    check("blocked path", [z, a, b, a], star)
    chain = [(0, 2, 1, 1), (1, 2, 2, 1), (2, 2, 3, 1), (3, 2, 4, 2)]
    check("three marks", [a, m, m, m, b], chain)
    check("branch with marks", [z, a, m, b, m, p],
          [(0, 0, 1, 2), (0, 1, 2, 1), (2, 2, 3, 2), (0, 2, 4, 1), (4, 2, 5, 0)])
