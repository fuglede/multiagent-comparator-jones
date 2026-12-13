#!/usr/bin/env python3
"""All gap braids for a cyclic stack of rank-one tangles of matching norm.

python3 -S scripts/jones-rank-one-farey.py '[["12",[2,1,-2]],["21",[4,4,-5]]]'
See notes/jones-rank-one-farey.md. Input moves are in execution order.
Use stack([(a,m),...]) to supply general Laurent blocks in y=-t.
"""

import argparse
import json
from math import gcd
from pathlib import Path
import runpy

singular = runpy.run_path(str(Path(__file__).with_name("jones-singular-powers.py")))
base = singular["base"]
add, sub, mul, shift, one, y, den, times, det, trace, braid, integral, identity = (
    base[k] for k in ("add", "sub", "mul", "shift", "one", "y", "den", "times",
                      "determinant", "trace", "braid", "integral", "identity"))
K = [[den, one], [{1: -1}, den]]


def star(f):
    return {-k: v for k, v in f.items()}


def adjoint(m):
    return [[star(f) for f in column] for column in zip(*m)]


def adjugate(m):
    (a, b), (c, d) = m
    return [[d, shift(b, 0, -1)], [shift(c, 0, -1), a]]


def divide(f, g):
    """Exact Laurent division."""
    assert g
    q = {}
    if f:
        low = min(f)-min(g)
        while f:
            k = max(f)-max(g)
            c, rem = divmod(f[max(f)], g[max(g)])
            if k < low or rem:
                raise ValueError("nonintegral Laurent quotient")
            q[k] = c
            f = sub(f, shift(g, k, c))
    return q


def primitive(f):
    if not f:
        return {}
    content = gcd(*f.values())
    if f[max(f)] < 0:
        content = -content
    return {i-min(f): c//content for i, c in f.items()}


def common(f, g):
    """Laurent gcd up to units, using pseudo-remainders."""
    content = gcd(*f.values(), *g.values())
    f, g = primitive(f), primitive(g)
    while g:
        while f and max(f) >= max(g):
            f = sub(shift(f, 0, g[max(g)]), shift(g, max(f)-max(g), f[max(f)]))
        f, g = g, primitive(f)
    return shift(f, 0, content)


def matrix(u, v):
    return times([[mul(a, star(b)) for b in v] for a in u], K)


def norm(u):
    return trace(matrix(u, u))


def factor(a, m):
    if a or det(m) or not any(f for row in m for f in row):
        raise ValueError("require through zero and matrix of rank exactly one")
    block = [[divide(f, det(K)) for f in row] for row in times(m, adjugate(K))]
    col = next(z for z in zip(*block) if any(z))
    g = common(*col)
    u = [divide(f, g) for f in col]
    j = next(i for i, f in enumerate(u) if f)
    v = [star(divide(z, u[j])) for z in block[j]]
    assert matrix(u, v) == m
    if norm(u) != den or norm(v) != den:
        raise ValueError("self-pairing differs from that of a matching")
    return u, v


def derivative(f):
    return sum(k*v for k, v in f.items())


def unit(f):
    return len(f) == 1 and abs(next(iter(f.values()))) == 1


def gap(u, v):
    """Join output u to input v. U and V are in matrix order."""
    m, left, right = base["normalize"](matrix(u, v))
    assert integral(m) == [[1, 0], [0, 0]] and derivative(m[1][1]) == 0
    slopes = base["trace_terms"](m)
    # tr(M R^i L^j) has value 1 at 1. Its derivative gives the only
    # possible exponent of a unit. The ij coefficient vanishes by rank one.
    d = (-derivative(m[0][1]), 1+derivative(m[1][0]))
    slopes[d] = sub(slopes.get(d, {}), shift(mul(den, den), derivative(trace(m))))
    terms = {w: f for w, f in slopes.items() if f}
    if not terms:
        return dict(case="all pairs", U=left, V=right, order="V R^i L^j U Z^h")
    hits = base["loci"]["solve"](2, terms)
    if not hits:
        return dict(case="empty")
    assert len(hits) == 1 and not hits[0]["basis"]
    i, j = hits[0]["origin"]
    word = right+base["power"]((2,), i)+base["power"]((1,), j)+left
    assert unit(trace(times(matrix(u, v), braid(word))))
    return dict(case="one projective braid", G=word, order="G Z^h")


def stack(layers):
    if not layers:
        raise ValueError("empty stack")
    pairs = [factor(*z) for z in layers]
    return [gap(u, v) for (u, _), (_, v) in zip(pairs, pairs[1:]+pairs[:1])]


def lee_label():
    """Exact evaluation of Lee's 40 factors (arXiv:2405.16607v3, p.32).

    Conjugate each elementary matrix by diag(1,-Phi) and set t=-y.
    Inverses use adjugates since the product is projective.
    """
    phi = {-1: -1, 0: 1, 1: -1}
    word = ([(i, 1) if i % 2 == 0 else (-1, i) for i in range(1, 10)] +
            [(-11, 8), (13, 17), (-18, 19), (25, 9), (8, 31), (-41, 17),
             (31, 46), (-38, 43), (29, 37), (-20, 23)] +
            [(-i, 1) if i % 2 else (1, i) for i in range(21, 0, -1)])
    out = identity
    for j, (n, d) in enumerate(word):
        f = {-1 if j % 2 else 1: -d*d, 0: -n*n}
        g = {0: (-1 if j % 2 else 1)*n*d}
        elem = [[f, shift(mul(phi, star(g)), 0, -1)], [g, star(f)]]
        out = times(out, elem)
        content = gcd(*(a for row in out for f in row for a in f.values()))
        out = [[{k: c//content for k, c in f.items()} for f in row] for row in out]
    assert det(out) == one and integral(out) == [[1, 0], [0, 1]]
    assert max(out[0][0])-min(out[0][0]) == 40
    change = [[one, {0: -1}], [{}, den]]
    m = times(times(change, out), adjugate(change))
    m = [[divide(f, den) for f in row] for row in m]
    jet = singular["powers"]["jet"]
    assert [[jet(f, 2) for f in row] for row in m] == [
        [[1, 0, 120], [0, 0, -60]], [[0, 0, 900], [1, 0, -120]]]
    assert times(times(adjoint(m), K), m) == K and m[1][0]
    return m


def self_test():
    for name in ("11", "12", "21", "22"):
        assert stack([singular["rational"](base["three"]["names"].index(name), ())])[
            0]["case"] == "all pairs"
    layers = [singular["rational"](i, w) for i, w in enumerate(
              [(2, 1, -2), (4, 4, -5), (1, -4, 2, 5), (2, 2, 2, -1)])]
    assert all(row["case"] == "all pairs" for row in stack(layers))
    # These are algebraic fixtures. There is no tangle realization assumed.
    a = lee_label()
    u, v = zip(*a)
    m = matrix(u, v)
    assert gap(u, (one, {}))["case"] == "empty"
    data = stack([({}, m)])
    assert data[0]["case"] == "one projective braid"
    assert integral(braid(data[0]["G"])) in ([[1, 0], [0, 1]], [[-1, 0], [0, -1]])
    assert not unit(trace(times(m, braid((1, 2)))))
    hit = stack([({}, times(braid((2, 1, -2)), m))])[0]
    assert hit["case"] == "one projective braid"
    assert integral(braid(hit["G"]+(2, 1, -2))) in ([[1, 0], [0, 1]], [[-1, 0], [0, -1]])
    print("All three lists checked, including the algebraic example from Lee's word.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("layers", nargs="?", type=json.loads)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.layers:
        print(json.dumps(stack([singular["rational"](base["three"]["names"].index(s), w)
                                for s, w in args.layers]), indent=2))
    else:
        parser.error("provide a JSON stack or use --self-test")
