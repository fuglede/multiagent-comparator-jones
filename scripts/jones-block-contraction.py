#!/usr/bin/env python3
"""Compute the Jones polynomial by removing leaf blocks of the binary form.

Use a knot braid or a signed Gauss word (--gauss). The input is assumed
classical. The state count can be exponential for large individual blocks
or a large remaining core. See notes/jones-block-contraction.md.
"""
from collections import defaultdict
from itertools import product
from math import prod
from pathlib import Path
from runpy import run_path

single = run_path(str(Path(__file__).with_name("jones-one-negative-class.py")))
lift = run_path(str(Path(__file__).with_name("jones-checkerboard-lift.py")))
flow = lift["flow"]
add, mul, shift = flow["add"], flow["mul"], flow["shift"]


def split_data(word, signs):
    """Use a basis of actual labels. Extra supports determine the blocks."""
    if sorted(word) != [i for i in range(len(signs)) for _ in (0, 1)]:
        raise ValueError("use consecutive names, each appearing twice")
    rows = flow["interlacement"](word)
    basis = flow["echelon"](rows)[0]
    inverse = lift["binary_inverse"]([flow["restrict"](rows[j], basis) for j in basis])
    omega = inverse[:]
    n = len(basis)
    labels = defaultdict(int)
    for row, m in zip(rows, signs):
        if row:
            x = flow["apply"](inverse, flow["restrict"](row, basis))
            labels[x] += m
    parent = list(range(n))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for x, m in labels.items():
        first = x.bit_length()-1
        for i in range(n):
            if x >> i & 1:
                if m % 2:
                    omega[i] ^= x
                parent[find(i)] = find(first)
    blocks, weights = defaultdict(list), defaultdict(list)
    for i in range(n):
        blocks[find(i)].append(i)
    for x, m in labels.items():
        weights[find(x.bit_length()-1)].append((x, m))
    graph = {b: set() for b in blocks}
    for i in range(n):
        for j in range(n):
            if omega[i] >> j & 1:
                if find(i) == find(j):
                    raise ValueError("nonzero pairing inside a cyclic block")
                graph[find(i)].add(find(j))
    return omega, blocks, weights, graph


def cut(space, functional):
    """Intersect with the kernel of one binary functional."""
    pivot = next((v for v in space if (v & functional).bit_count() % 2), 0)
    if not pivot:
        return space
    vectors = [v ^ pivot if (v & functional).bit_count() % 2 else v
               for v in space if v != pivot]
    return tuple(sorted(flow["echelon"](vectors)[1].values()))


def collect(table, space, poly):
    if poly:
        value = add(table.get(space, {}), poly)
        if value:
            table[space] = value
        else:
            table.pop(space, None)


def local_table(indices, labels):
    table = {tuple(1 << i for i in indices): {0: 1}}
    for x, m in labels:
        out = {}
        for u, weight in table.items():
            present = shift(weight, m, 1)
            collect(out, u, present)
            collect(out, cut(u, x), add(weight, shift(weight, m, -1)))
        table = out
    return table


def contract(leaf, neighbor, omega, powers):
    out = {}
    for u, a in leaf.items():
        factor = mul(a, powers[len(u)])
        restrictions = [flow["apply"](omega, v) for v in u]
        for w, b in neighbor.items():
            for functional in restrictions:
                w = cut(w, functional)
            collect(out, w, mul(factor, b))
    return out


def evaluate(word, signs):
    omega, blocks, weights, graph = split_data(word, signs)
    tables = {i: local_table(cols, weights[i]) for i, cols in blocks.items()}
    powers = [{0: 1}]
    for _ in omega:
        powers.append(mul(powers[-1], flow["loop_squared"]))
    scalar = {0: 1}
    initial = prod(map(len, tables.values()))
    while True:
        i = next((i for i, adj in graph.items() if len(adj) <= 1), None)
        if i is None:
            break
        neighbors = graph.pop(i)
        leaf = tables.pop(i)
        if neighbors:
            j, = neighbors
            graph[j].remove(i)
            tables[j] = contract(leaf, tables[j], omega, powers)
        else:
            scalar = mul(scalar, contract(leaf, {(): {0: 1}}, omega, powers).get((), {}))

    terms = defaultdict(dict)
    for entries in product(*(table.items() for table in tables.values())):
        vectors = [v for space, _ in entries for v in space]
        restricted = [flow["apply"](vectors, flow["apply"](omega, v)) for v in vectors]
        r = len(flow["echelon"](restricted)[0])
        assert r % 2 == 0
        h = len(vectors)-r//2
        weight = {0: 1}
        for _, poly in entries:
            weight = mul(weight, poly)
        terms[h] = add(terms[h], weight)
    value = {}
    for h, weight in terms.items():
        value = add(value, mul(powers[h], weight))
    value = mul(value, scalar)
    for _ in range(len(omega)//2):
        value = flow["divide_loop_squared"](value)
    stats = dict(blocks=len(blocks), initial_product=initial, core=len(graph),
                 core_product=prod(map(len, tables.values())))
    return {i: (-v if i % 2 else v) for i, v in value.items()}, stats


def analyze(word, signs):
    poly, stats = evaluate(word, signs)
    return dict(stats, coefficients=dict(sorted(poly.items())))


def self_test():
    examples = [(1, []), (2, [1]), (2, [-1, 1, 1]), (3, [1, -2]*2),
                (3, [1, -2]*4), (4, [1, -2, 3]*3),
                (4, [1, -2, 3, -3, 2, -1, 1, 2, 3])]
    for width, braid in examples:
        word = flow["gauss_word"](width, braid)
        signs = [1 if i > 0 else -1 for i in braid]
        value, _ = evaluate(word, signs)
        assert value == flow["direct"](width, braid)
        varied = [s*(2*i+1) for i, s in enumerate(signs)]
        assert evaluate(word, varied)[0] == flow["evaluate"](*flow["binary_data"](word, varied))
    chain = run_path(str(Path(__file__).with_name("jones-negative-blocks.py")))
    for g in (2, 4):
        word, signs = chain["theta_chain"](g)
        value, stats = evaluate(word, signs)
        assert stats["core"] == 0 and stats["core_product"] == 1
        assert value == flow["evaluate"](*flow["binary_data"](word, signs))
    print("Verified leaf contraction on seven braid closures, odd twists and two theta chains.")


if __name__ == "__main__":
    single["command_line"](analyze, self_test, __doc__)
