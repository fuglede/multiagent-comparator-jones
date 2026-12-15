#!/usr/bin/env python3
"""Knot diagrams and Jones polynomials for cycles with a square on each edge.

See notes/jones-square-detours.md. The arguments are one nonzero signed
half-length per cycle vertex. --gauss prints the expanded signed word.
"""
import argparse
from math import factorial, prod
from pathlib import Path
from runpy import run_path

contract = run_path(str(Path(__file__).with_name("jones-block-contraction.py")))
flow, lift = contract["flow"], contract["lift"]
add, mul, shift = flow["add"], flow["mul"], flow["shift"]


def cycle(order):
    """Double occurrence word with the prescribed interlacement cycle."""
    n = len(order)
    out = [order[0], order[-1]]
    for i in range(1, n):
        out.extend([order[i], order[i-1]])
    return out


def glue(a, b, v):
    """Identify just the common vertex v of two graphs."""
    def split(word):
        i, j = [k for k, x in enumerate(word) if x == v]
        return word[i+1:j], word[j+1:]+word[:i]
    x, y = split(a)
    p, q = split(b)
    return [v]+x+p+[v]+q+y


def detours(weights, cycles):
    """Base cycles meet earlier ones in one vertex each."""
    n = len(weights)
    values = list(weights)
    edges, word, old = [], [], set()
    for vertices in cycles:
        order = []
        for v, w in zip(vertices, vertices[1:]+vertices[:1]):
            u = len(values)
            order.extend([v, u, u+1])
            values.extend([-weights[w], -weights[v]])
            edges.append((v, w, u, u+1))
        if old:
            common, = old & set(vertices)
            word = glue(word, cycle(order), common)
        else:
            word = cycle(order)
        old.update(vertices)
    assert old == set(range(n))
    graph = [0]*len(values)
    for v, w, p, q in edges:
        for x in (p, q, p):
            i, j = [k for k, name in enumerate(word) if name == x]
            word[i+1:j] = word[i+1:j][::-1]
        word = [p if name == q else q if name == p else name for name in word]
        for x, y in ((v, p), (p, q), (q, w), (v, w)):
            graph[x] |= 1 << y
            graph[y] |= 1 << x
    assert flow["interlacement"](word) == graph
    return word, values


def expand(word, values):
    visits, signs, out = {}, [], []
    for i, b in enumerate(values):
        start = len(signs)
        signs.extend([1 if b > 0 else -1]*(2*abs(b)))
        visits[i] = list(range(start, len(signs)))
    for i in word:
        out.extend(visits[i])
        visits[i].reverse()
    return out, signs


def formula(weights):
    """The two invariant subspaces in the Fourier calculation. Work in X=-t."""
    one, d = {0: 1}, flow["loop_squared"]
    power = add(d, {0: -2})
    for _ in range(len(weights)//2):
        power = mul(power, d)
    first, second = one, power
    for b in weights:
        first = mul(first, add(one, shift(add(d, {0: -1}), 2*b, 1)))
    result = add(first, second)
    for b in weights:
        result = mul(result, {-4*b: 1, -2*b: -1})
    for _ in weights:
        result = flow["divide_loop_squared"](result)
    return {i: (-v if i % 2 else v) for i, v in add(one, result).items()}


def self_test():
    for weights in [[1]*4, [1, -2, 1, 3], [1]*6, [-1, 2, 1, 1, -1, 1]]:
        r = len(weights)
        word, signs = expand(*detours(weights, [list(range(r))]))
        value, stats = contract["evaluate"](word, signs)
        assert stats["blocks"] == r and value == formula(weights)
        assert len(flow["binary_data"](word, signs)[0]) == 2*r
        if r == 4:
            assert value == flow["evaluate"](*flow["binary_data"](word, signs))
        assert lift["minus_one"](value) == (1-(-1)**(r//2)*2**r*prod(weights))**2
        for k in range(1, r+1):
            want = 0 if k < r else factorial(r)*(2**r+2)*prod(weights)
            assert sum(i**k*v for i, v in value.items()) == want
    # Longer cycle and a graph with one vertex of degree four.
    for weights, cycles in [([1]*12, [list(range(12))]),
                            ([1, -2, 1, 2, -1, 1, 1], [[0, 1, 2, 3], [0, 4, 5, 6]])]:
        word, signs = expand(*detours(weights, cycles))
        d = lift["determinant"](lift["matrix"](*lift["lift"](word, signs)))
        assert abs(d) >= 3**sum(map(len, cycles))
        if len(cycles) == 1:
            assert abs(d) == (1-2**12)**2
    print("Verified the cycle formula, determinant and first nonzero moments, and a shared vertex.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--gauss", action="store_true")
    parser.add_argument("weights", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    weights = args.weights
    if len(weights) < 4 or len(weights) % 2 or not all(weights):
        parser.error("use an even number of at least four nonzero signed half-lengths")
    if args.gauss:
        word, signs = expand(*detours(weights, [list(range(len(weights)))]))
        print(*((i+1)*signs[i] for i in word))
    else:
        print(dict(sorted(formula(weights).items())))


if __name__ == "__main__":
    main()
