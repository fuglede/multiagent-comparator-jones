#!/usr/bin/env python3
"""Check shortest cycle weights against full Jones polynomials on fixed examples.

See notes/jones-annular-cycles.md and notes/jones-cycle-determinant.md.
The weight command takes the consecutive
vertex labels of a directed cycle in the order of travel along the knot.
It uses one representative per orbit of proper three-edge-colorings and is
intended for short cycles. Nonvanishing itself needs no enumeration.
"""

import argparse
from math import comb, factorial
from pathlib import Path
import runpy


def weight(order):
    """Edges i go from i to i+1, in zero-based cyclic notation."""
    s = len(order)
    if s < 2 or sorted(order) != list(range(s)):
        raise ValueError("use a permutation of 0,...,s-1 of length at least two")
    word = [e for v in reversed(order) for e in ((v-1) % s, v)]
    ends = [[i for i, x in enumerate(word) if x == e] for e in range(s)]
    crossings = [(i, j) for i, (a, b) in enumerate(ends)
                 for j, (c, d) in enumerate(ends) if a < c < b < d]

    def signed_sum(colors):
        if len(colors) == s:
            if colors[-1] == colors[0]:
                return 0
            return (-1)**sum(colors[i] != colors[j] for i, j in crossings)
        return sum(signed_sum(colors + [c]) for c in range(3) if c != colors[-1])

    return 6*signed_sum([0, 1])


tl = runpy.run_path(str(Path(__file__).with_name("jones-power-test.py")))


def word(w, j, a, m, side, turns=0):
    """Optional initial pure twist on the first two outputs if a = 1."""
    assert 1 <= j <= w//2 and 1 <= a <= w//2 and side in (-1, 1)
    assert not turns or a == 1
    p = 2*w-2*j  # bottom point 2j+1, clockwise and one-based
    initial = (1 if turns > 0 else -1,)*(2*abs(turns))
    slide = initial + tuple(side*i for i in range(2*a, p-1))
    twist = (p-1, p) * (3*abs(m))
    if m < 0:
        twist = tl["inverse"](twist)
    return slide+twist+tl["inverse"](slide)


def layer(r, edges):
    """Act on a matching around the entire boundary in clockwise order."""
    w = 2*r+1
    state = [w]
    for i in range(1, w, 2):
        state.extend((i+1, i))
    state.append(0)
    for i in range(w+1, 2*w, 2):
        state.extend((i+1, i))
    vector = {tuple(state): {0: 1}}
    for edge in edges:
        m = edge[2]
        for c in word(w, *edge):
            step = {x: tl["cap"](x, abs(c)-1) for x in vector}
            vector = tl["advance"](vector, step, 1 if c > 0 else -1)
        vector = {x: {k-6*m: v for k, v in f.items()} for x, f in vector.items()}
    return vector


def glue(top, bottom=None):
    """Stack two matchings, or make the ordinary closure of a single one."""
    w = len(top)//2
    new = bottom is not None
    ids = list(range((2+new)*w))

    def root(i):
        while ids[i] != i:
            i = ids[i]
        return i

    loops = 0
    for matching, offset in ((top, 0), (bottom, w if new else 0)):
        for i in range(w if matching is None else 2*w):
            j = 2*w-1-i if matching is None else matching[i]
            if j < i:
                continue

            def label(k):
                return offset+(k if k < w else 3*w-1-k)

            a, b = root(label(i)), root(label(j))
            if a == b:
                loops += 1
            else:
                ids[a] = b
    if not new:
        return (), loops-1
    exposed = [root(k if k < w else 4*w-1-k) for k in range(2*w)]
    mate = [-1]*len(exposed)
    for i, k in enumerate(exposed):
        if mate[i] < 0:
            j = exposed.index(k, i+1)
            mate[i], mate[j] = j, i
    return tuple(mate), loops


def stack(a, b=None):
    out = {}
    for x, f in a.items():
        for y, g in ({None: {0: 1}} if b is None else b).items():
            z, loops = glue(x, y)
            product = {}
            for k, c in g.items():
                tl["add_shift"](product, f, k, c)
            for i in range(loops+1):
                tl["add_shift"](out.setdefault(z, {}), product, loops-2*i,
                                (-1)**loops*comb(loops, i))
    return {x: f for x, f in out.items() if f}


def jones(r, layers):
    diagram = layer(r, layers[0])
    for edges in layers[1:]:
        diagram = stack(layer(r, edges), diagram)
    poly = stack(diagram)[()]
    assert all(k % 2 == 0 for k in poly)
    return {k//2: v for k, v in poly.items()}


def fox_entry(r, edge):
    """Twist once on this disk, read the marked input response."""
    w = 2*r+1
    j, a, _, *path = edge
    x = [0]*(2*w)
    x[2*a-1] = x[2*a] = 1
    y = list(x)
    for c in word(w, j, a, 1, *path):
        i = abs(c)-1
        u, v = y[i:i+2]
        y[i:i+2] = [v, 2*v-u] if c > 0 else [2*u-v, u]
    d = 2*w-2*j-1
    entry = y[d]
    assert entry % 4 == 2
    x[d] = x[d+1] = entry
    assert x == y
    return entry


def square(r, layers, selected=()):
    """Square determinant after adding the selected even edges once."""
    det = runpy.run_path(str(Path(__file__).with_name(
        "jones-annular-determinant.py")))["determinant"]
    size = r*len(layers)
    matrix = [[0]*size for _ in range(size)]
    for i, layer_edges in enumerate(layers):
        for k, edge in enumerate(layer_edges):
            if edge[2] % 2 or (i, k) in selected:
                row = matrix[i*r+edge[0]-1]
                col = ((i+1)*r+edge[1]-1) % size
                row[:] = [-v for v in row]
                row[col] += fox_entry(r, edge)
    for i, row in enumerate(matrix):
        row[i] -= 1
    return det(matrix)**2


def check_minus(r, layers, selections, expected):
    """Compare the predicted first coefficient of V(-exp(x))-1."""
    n = len(selections[0])
    total = 0
    for selected in selections:
        assert len(selected) == n
        factor = 1
        for i, k in selected:
            m = layers[i][k][2]
            assert m % 2 == 0
            factor *= 3*m//2
        total += factor*(square(r, layers, selected)-1)
    assert total == expected, total
    f = jones(r, layers)
    f[0] = f.get(0, 0)-1
    for i in range(n+1):
        m = sum(c*(-1 if k % 2 else 1)*k**i for k, c in f.items())
        assert m == (factorial(i)*total if i == n else 0), (i, m, total)
    return f


def check(r, layers, degree=None, leading=None, even=False):
    f = jones(r, layers)
    if degree is None:
        assert f == {0: 1}, f
        return
    f[0] = f.get(0, 0)-1
    for i in range(degree+1):
        m = sum(c*k**i for k, c in f.items())
        assert m == (factorial(i)*leading if i == degree else 0), (i, m, leading)
        if even and i < degree:
            for b in range(3):
                assert sum(c*(-1 if k % 2 else 1)*k**i
                           for k, c in f.items() if k % 3 == b) == 0


def self_test():
    for s in range(2, 9):
        assert weight(list(range(s))) == 2+(-2)**s
    loop = [(1, 1, 2, 1)]
    check(1, [loop]*3, 3, -48, even=True)
    check(2, [[(2, 1, 1, -1), (2, 1, -2, 1)]])
    edge = [(1, 2, 1, -1)]
    both = edge+[(2, 1, -1, 1)]
    check(2, [both], 2, -6)
    check(2, [both]*2, 2, -12)
    check(2, [both]*3, 6, -weight([0, 3, 4, 1, 2, 5]))
    check(2, [edge, [(2, 1, -2, 1), (2, 1, 1, -1)]], 2, -6)
    check(3, [[(3, 1, 2, 1), (2, 3, -2, -1), (1, 2, 2, 1)]], 3, 48, even=True)
    check(3, [[(1, 3, 1, -1), (2, 1, 1, 1), (3, 2, 1, -1)]], 3, 6)
    check_minus(1, [[(1, 1, 2, -1, 1)]]*2, [[(0, 0), (1, 0)]], 11016)
    check_minus(1, [[(1, 1, 1, 1)], loop, [(1, 1, 1, -1, 1)]], [[(1, 0)]], 1584)
    check_minus(2, [edge+[(2, 1, 2, 1), (2, 1, 5, 1), (2, 1, 1, 1, 1)]], [[]], 80)
    # The two shortest cycles contribute opposite signs at +1.
    arrows = [(1, 3), (3, 2), (2, 1), (3, 4), (4, 1)]
    f = check_minus(4, [[(j, a, 2, 1) for j, a in arrows]],
                    [[(0, 0), (0, 1), (0, 2)], [(0, 0), (0, 3), (0, 4)]], 2592)
    assert all(sum(c*k**i for k, c in f.items()) == 0 for i in range(4))
    print("Shortest cycle checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int, nargs="*")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        print(weight(args.order))
