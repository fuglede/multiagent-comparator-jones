#!/usr/bin/env python3
"""Check marked resolution signs and insertion curvature by ordinary crossings.

The only diagrams used are fixed four-braid examples with three marked
pairs. Each inserted parallel is itself a diagram with cups and caps.
See notes/jones-parallel-curvature.md.
"""

from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path
import runpy


ops = runpy.run_path(str(Path(__file__).with_name("jones-handcuff-tangle.py")))
tl, mul, delta = [ops[k] for k in ("tl", "mul", "delta")]
g = ops["gauss"]


def closure(events, strands=4):
    # q = A^(-2), ignoring the monomial A phases of crossings only.
    v = {tuple(reversed(range(2*strands))): {0: 1}}
    for e in events:
        if isinstance(e, int):
            step = {x: tl["cap"](x, abs(e)-1) for x in v}
            v = tl["advance"](v, step, 1 if e > 0 else -1)
        else:
            op, j = e
            v = ops["insert_turn"](v, j-1, op == "cup")
    out = {}
    for x, f in v.items():
        assert len(x) == 2*strands
        loops = 0
        # The trace arcs join ends in reverse boundary order.
        for _ in range(strands):
            x, loop = ops["cap"](x, len(x)//2-1)
            loops += int(loop)
        assert loops
        for _ in range(loops-1):
            f = mul(f, delta)
        tl["add_shift"](out, f)
    return out


def evaluate(f, boxes, order=0):
    # q = -i exp(-h/2). Each marked E has coefficient i.
    return g["add"](*(g["rotate"]((v*Fraction(-k, 2)**order, 0), boxes-k)
                      for k, v in f.items()))


def kappa(f):
    a, b, c = [evaluate(f, 0, j) for j in range(3)]
    assert sum(x*x for x in a) == 1
    return sum(y*y-x*z for x, y, z in zip(a, b, c))


def mark(j, mode):
    if mode == "I":
        return []
    if mode == "E":
        return [["cap", j], ["cup", j]]
    events = []
    for e in ops["cable"](mode):
        if isinstance(e, int):
            events.append(e+(j-1 if e > 0 else 1-j))
        else:
            events.append([e[0], e[1]+j-1])
    return events


def verify(blocks, pairs, companions):
    def fill(modes):
        word = []
        for i, j in enumerate(pairs):
            word.extend(blocks[i])
            word.extend(mark(j, modes.get(i, "I")))
        return closure(word+blocks[-1])

    original = fill({})
    scale = evaluate(original, 0)
    assert sum(x*x for x in scale) == 1

    def scaled(f, boxes, order=0):
        x, y = g["mul"]((scale[0], -scale[1]), evaluate(f, boxes, order))
        assert not y
        return x

    slope = scaled(original, 0, 1)
    singles, indices, squares = [], [], {}
    for j in range(3):
        f = fill({j: "E"})
        n = scaled(f, 1)
        # The ratio to the original bracket is (c+s*d)/(d-s*c).
        derivative = scaled(f, 1, 1)-n*slope
        singles.append(n)
        indices.append(2+n*n-2*derivative)  # f(Y)+1
    for j, k in combinations(range(3), 2):
        mixed = scaled(fill({j: "E", k: "E"}), 2)
        square = singles[j]*singles[k]-mixed
        assert square >= 0 and isqrt(int(square))**2 == square
        squares[j, k] = square
    triple = scaled(fill(dict.fromkeys(range(3), "E")), 3)
    a, b, c = singles
    x, y, z = squares.values()
    assert (triple-a*b*c+a*z+b*y+c*x)**2 == 4*x*y*z

    # v2, v3 for T(2,l) are -(3/8)(l²-1), -(l/4)(l²-1).
    m = [3*(l*l-1) for l in companions]
    w = [-6*l*(l*l-1) for l in companions]
    base = kappa(original)
    expected = base
    for j, n in enumerate(singles):
        change = m[j]*(m[j]-1)*n*n-2*w[j]*n+m[j]*indices[j]
        actual = kappa(fill({j: companions[j]}))-base
        assert change == actual, (j, change, actual)
        expected += change
    expected += 2*sum(m[j]*m[k]*v for (j, k), v in squares.items())
    actual = kappa(fill(dict(enumerate(companions))))
    assert expected == actual, (expected, actual)
    print("diagonal", *singles, "squares", *squares.values(), "curvature", actual)


if __name__ == "__main__":
    verify([[], [], [], [1, 2, 3]], [1, 2, 3], [3, -3, 5])
    verify([[1, -2, 3], [-1, -3, 2], [-2, 3, 1], [-3, 2, -1, 1, 2, 3]],
           [3, 1, 2], [-3, 3, 3])
