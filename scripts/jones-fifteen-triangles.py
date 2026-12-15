#!/usr/bin/env python3
"""A classical diagram with fifteen triangles and exact order six.

The full binary sum would be very large. Sum over each branch by
conditioning on the two color classes at the parent vertex instead.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

tree = run_path(str(Path(__file__).with_name("jones-triangle-tree.py")))
sparse = tree["sparse"]


def construction():
    # Pair vertices have nonnegative names. Other crossings have negative
    # names here, relabeled after building the whole word.
    word = [-1, 0, 1, -1, -2, 2, 0, -2, -3, 1, 2, -3]
    x = [3, 2, 2]
    # Blocks in parent-first order. The first is decorated on every edge.
    blocks = [(0, 1, 2)]
    labels = [(0, 1), (2, 0), (1, 2)]

    def insert(i, symbols):
        k = word.index(i)
        word[k:k+1] = symbols

    def bridge(i, value):
        j = len(x)
        x.append(value)
        insert(i, [j, i, j])
        blocks.append((i, j))
        return j

    def triangle(i):
        j, k = len(x), len(x)+1
        x.extend([1, 1])
        labels.append((j, k))
        z = -len(labels)
        insert(i, [j, k, i, z, j, k, z])
        blocks.append((i, j, k))
        return j, k

    for _ in range(4):
        triangle(0)
    triangle(1)
    triangle(2)
    triangle(bridge(0, 2))
    for k in range(7):
        u, v = triangle(bridge(0, 1))
        bridge(bridge(u, 2), 1)
        if k < 2:
            bridge(bridge(v, 2), 1)
    degree = Counter(i for block in blocks for i in block for j in block if i != j)
    extra = Counter(i for label in labels for i in label)
    lengths = [2*degree[i]+extra[i]-2*value for i, value in enumerate(x)]
    assert min(lengths) >= 0
    return word, x, lengths, blocks, labels


def example():
    word, x, lengths, _, labels = construction()
    base = [v if v >= 0 else len(x)-v-1 for v in word]
    assert set(base) == set(range(len(x)+len(labels)))
    return sparse["expand"](base, [int(b == 0) for b in lengths], [max(1, b) for b in lengths])


def self_test():
    word, signs = example()
    info = sparse["analyze"](word, signs)
    assert len(signs) == 325
    assert (info["cycle_rank"], info["triangles"], info["v2"], info["v3"]) == (15, 15, 0, 0)
    data = tree["many"]["prepare"](word, signs, info)
    assert tree["many"]["coefficients"](*data) == (0, 0)
    poly = tree["polynomial"](*data)
    assert sum(poly.values()) == 1
    assert (min(poly), max(poly)) == (-143, 114)
    assert sum(c*(-1 if i % 2 else 1) for i, c in poly.items()) == -482170118441495507853508522814709375
    assert tree["first_term"](poly) == (6, 2226)
    # Check the word against the intended graph, independently of the
    # ordering of the crossing names returned by the word parser.
    _, x, _, blocks, labels = construction()
    edges = [tuple(sorted(e)) for block in blocks for e in combinations(block, 2)]
    assert tree["polynomial"](edges, labels, x) == poly
    command = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
    result = command["analyze"](word, signs)
    assert result["erased"] == 0
    part, = result["summands"]
    assert (part["order"], part["coefficient"]) == (6, 2226)
    assert {7, 37} <= set(part["determinant_divisors"])
    print("Verified 325 crossings, 15 triangles and V(exp(h)) = 1 + 2226 h^6 + O(h^7).")


if __name__ == "__main__":
    self_test()
