#!/usr/bin/env python3
"""Compute the signed Jones evaluation at -1 from a knot's crossing word.

Input is a braid with knot closure, or a signed Gauss word (--gauss).
In the latter, both occurrences of a crossing have its writhe sign.
The algorithm assumes a classical diagram. It is not a planarity test.
See notes/jones-checkerboard-lift.md.
"""
import argparse
from collections import deque
from math import prod
from pathlib import Path
from runpy import run_path


flow = run_path(str(Path(__file__).with_name("jones-seifert-flow.py")))


def binary_inverse(rows):
    n = len(rows)
    a = [x | 1 << (i+n) for i, x in enumerate(rows)]
    for i in range(n):
        k = next((k for k in range(i, n) if a[k] >> i & 1), None)
        if k is None:
            raise ValueError("basis pairing is singular")
        a[i], a[k] = a[k], a[i]
        for j in range(n):
            if j != i and a[j] >> i & 1:
                a[j] ^= a[i]
    return [x >> n for x in a]


def sign_graph(graph):
    """Sign the edges of a bipartite graph known to have a TU signing."""
    n = len(graph)
    signed = [dict() for _ in graph]
    color = [None]*n
    for start in range(n):
        if color[start] is not None:
            continue
        queue = deque([start])
        color[start] = 0
        while queue:
            i = queue.popleft()
            for j in sorted(graph[i]):
                if color[j] is None:
                    color[j] = 1-color[i]
                    signed[i][j] = signed[j][i] = 1
                    queue.append(j)
                elif color[j] == color[i]:
                    raise ValueError("graph is not bipartite")
    # A shortest path of signed edges closing an unsigned edge
    # gives a chordless cycle when minimized over all start vertices.
    while True:
        best = None
        for start in range(n):
            if len(graph[start]) == len(signed[start]):
                continue
            queue = deque([(start, 0, 1)])
            seen = {start}
            while queue:
                i, d, product = queue.popleft()
                if best and d >= best[0]:
                    break
                if i in graph[start] and i not in signed[start]:
                    best = (d, start, i, product)
                    break
                for j, sign in signed[i].items():
                    if j not in seen:
                        seen.add(j)
                        queue.append((j, d+1, product*sign))
        if best is None:
            assert all(set(signed[i]) == graph[i] for i in range(n))
            return signed
        d, i, j, product = best
        signed[i][j] = signed[j][i] = (-1)**((d+1)//2)*product


def lift(word, lengths, order=None):
    """Crossing names are zero-based. Each signed twist length must be odd.

    Return the symmetric interaction matrix, basis labels and extra labels.
    Each label has a representative crossing, signed total and integral column.
    """
    if any(m % 2 == 0 for m in lengths):
        raise ValueError("each crossing needs an odd signed length")
    if sorted(word) != [i for i in range(len(lengths)) for _ in (0, 1)]:
        raise ValueError("each crossing must occur twice")
    rows = flow["interlacement"](word)
    reps, totals = {}, {}
    for i, (row, m) in enumerate(zip(rows, lengths)):
        if row:
            reps.setdefault(row, i)
            totals[row] = totals.get(row, 0)+m
    if order is None:
        labels = sorted(reps, key=lambda x: -abs(totals[x]))
    else:
        if sorted(order) != list(range(len(lengths))):
            raise ValueError("the ordering must be a permutation of the crossings")
        labels = list(dict.fromkeys(rows[i] for i in order if rows[i]))
    base = [labels[i] for i in flow["echelon"](labels)[0]]
    indices = [reps[x] for x in base]
    rest = [x for x in labels if x not in base]
    n = len(base)
    if n % 2:
        raise ValueError("odd interlacement rank")
    pairing = [flow["restrict"](x, indices) for x in base]
    inverse = binary_inverse(pairing)
    columns = [flow["apply"](inverse, flow["restrict"](x, indices)) for x in base+rest]
    assert columns[:n] == [1 << i for i in range(n)]
    omega = inverse[:]
    for x, col in zip(base+rest, columns):
        if totals[x] % 2:
            for i in range(n):
                if col >> i & 1:
                    omega[i] ^= col
    graph = [set() for _ in labels]
    for j, col in enumerate(omega+columns[n:]):
        for i in range(n):
            if col >> i & 1:
                graph[i].add(j)
                graph[j].add(i)
    signed = sign_graph(graph)
    interaction = [[signed[i].get(j, 0) for j in range(n)] for i in range(n)]
    basis = [(reps[x], totals[x], [int(i == j) for i in range(n)]) for j, x in enumerate(base)]
    extra = [(reps[x], totals[x], [signed[i].get(j, 0) for i in range(n)])
             for j, x in enumerate(rest, n)]
    return interaction, basis, extra


def matrix(interaction, basis, extra):
    a = [row[:] for row in interaction]
    for _, m, col in basis+extra:
        support = [i for i, x in enumerate(col) if x]
        for i in support:
            for j in support:
                a[i][j] += m*col[i]*col[j]
    return a


def determinant(a):
    """Fraction-free elimination, with row pivoting."""
    if not a:
        return 1
    a = [row[:] for row in a]
    sign = prev = 1
    for i in range(len(a)-1):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        cur = a[i][i]
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                v = cur*a[j][k]-a[j][i]*a[i][k]
                assert v % prev == 0
                a[j][k] = v // prev
        prev = cur
    return sign*a[-1][-1]


def lower_bound(interaction, basis, extra):
    """Return a certified lower bound, or None if the test is inconclusive."""
    lengths = [m for _, m, _ in basis]
    if not lengths or not all(lengths):
        return None
    d = [sum(x != 0 and a*b > 0 for x, b in zip(row, lengths))
         for row, a in zip(interaction, lengths)]
    budget = list(map(abs, lengths))
    for _, m, col in extra:
        opposite = [i for i, x in enumerate(col) if x and m*lengths[i] < 0]
        for i in opposite:
            budget[i] -= abs(m)*len(opposite)
    if any(b < max(1, count) for b, count in zip(budget, d)):
        return None
    if any(b == count for b, count in zip(budget, d)):
        return 3
    p = sum(m > 0 for m in lengths)
    q = len(lengths)-p
    return max((p+1)*(q+1), prod(b-count for b, count in zip(budget, d)))


def minus_one(poly):
    return sum(x*(-1 if j % 2 else 1) for j, x in poly.items())


def self_test():
    tests = [(1, []), (2, [1]), (2, [1]*3), (2, [1, -1, 1, -1, 1]),
             (3, [1, -2]*2), (3, [1, 2]*5), (4, [1, -2, 3]*3),
             (4, [1, -2, 3, -3, 2, -1, 1, 2, 3])]
    for width, braid in tests:
        word = flow["gauss_word"](width, braid)
        signs = [1 if x > 0 else -1 for x in braid]
        for lengths in (signs, [m*(2*i+1) for i, m in enumerate(signs)]):
            omega, totals = flow["binary_data"](word, lengths)
            expected = minus_one(flow["evaluate"](omega, totals))
            if lengths == signs:
                assert expected == minus_one(flow["direct"](width, braid))
            for order in (None, list(reversed(range(len(braid))))):
                data = lift(word, lengths, order)
                a = matrix(*data)
                assert all(row[i] % 2 == 0 for i, row in enumerate(a))
                assert (-1)**(len(a)//2)*determinant(a) == expected
                assert (lower_bound(*data) or 1) <= abs(expected)
    for width, k in [(4, 3), (5, 4), (3, 5)]:
        word = flow["gauss_word"](width, list(range(1, width))*k)
        n = (k-1)*(width-1)
        data = lift(word, [2*k+1]*n+[-1]*(width-1))
        assert max(sum(map(abs, row)) for row in data[0]) <= k
        assert 2**n <= lower_bound(*data) <= abs(determinant(matrix(*data)))
    print("Verified eight diagrams with two length choices and two basis orders, and three repeating projections.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--gauss", action="store_true", help="use a signed Gauss word")
    parser.add_argument("--lengths", help="comma-separated odd signed lengths in crossing order")
    parser.add_argument("diagram", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if not args.diagram:
        parser.print_help()
        return
    if args.gauss:
        word = [abs(x)-1 for x in args.diagram]
        values = {abs(x)-1: 1 if x > 0 else -1 for x in args.diagram}
        if sorted(word) != [i for i in range(len(values)) for _ in (0, 1)]:
            parser.error("use consecutive names from one, appearing twice each")
        if any(values[i] != (1 if x > 0 else -1) for i, x in zip(word, args.diagram)):
            parser.error("both visits need the same writhe sign")
        lengths = [values[i] for i in range(len(values))]
    else:
        width, *braid = args.diagram
        word = flow["gauss_word"](width, braid)
        lengths = [1 if x > 0 else -1 for x in braid]
    if args.lengths:
        lengths = list(map(int, args.lengths.split(",")))
    data = lift(word, lengths)
    a = matrix(*data)
    print("Basis representatives (one-based)", [j+1 for j, _, _ in data[1]])
    print("Extra labels", [(j+1, m, c) for j, m, c in data[2]])
    print("Matrix", a)
    print("Signed Jones value at -1", (-1)**(len(a)//2)*determinant(a))
    print("Lower bound on absolute value", lower_bound(*data))


if __name__ == "__main__":
    main()
