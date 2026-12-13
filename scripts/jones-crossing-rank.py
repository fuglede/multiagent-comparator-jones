#!/usr/bin/env python3
"""Compute the symmetric crossing matrix of a determinant-one closed braid.

Example: python3 -S scripts/jones-crossing-rank.py 2 1 -1 1
The self-test compares principal minors to actual Seifert resolutions.
See notes/jones-crossing-rank.md.
"""

import argparse
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
import runpy


bracket = runpy.run_path(str(Path(__file__).with_name("jones-parallel-curvature.py")))


def reduce_matrix(matrix):
    """Return rank, determinant and right half of row-reduced [M|I]."""
    n = len(matrix)
    a = [[Fraction(x) for x in row]+[Fraction(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    rank, det = 0, 1
    for j in range(n):
        k = next((i for i in range(rank, n) if a[i][j]), None)
        if k is None:
            continue
        if k != rank:
            a[k], a[rank] = a[rank], a[k]
            det = -det
        pivot = a[rank][j]
        det *= pivot
        a[rank] = [x/pivot for x in a[rank]]
        for i in range(n):
            if i != rank and a[i][j]:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[rank])]
        rank += 1
    return rank, det if rank == n else 0, [row[n:] for row in a]


def crossing_matrix(width, word, black=1):
    """In annular projection, the black gaps have one fixed parity."""
    p = list(range(width))
    sites = [[] for _ in range(width+1)]
    for j, c in enumerate(word):
        k = abs(c)
        if not 0 < k < width:
            raise ValueError(f"invalid generator {c}")
        sites[k].append(j)
        p[k-1], p[k] = p[k], p[k-1]
    if width < 2 or not word:
        raise ValueError("use at least two strands and a nonempty braid")
    i = p[0]
    for _ in range(width-1):
        if not i:
            raise ValueError("not a knot")
        i = p[i]

    # Gap i is divided into sectors by crossings with index i.
    # Label each sector by its preceding crossing, allowing wraparound.
    vertices = [(i, j) for i in range(black, width+1, 2) for j in (sites[i] or [-1])]

    def before(i, j):
        if not sites[i]:
            return i, -1
        return i, next((k for k in reversed(sites[i]) if k < j), sites[i][-1])

    columns, signs, turn = [], [], []
    for j, c in enumerate(word):
        k = abs(c)
        s = 1 if c > 0 else -1
        if k % 2 == black:
            a, b = before(k, j), (k, j)
            signs.append(s)
            turn.append(0)
        else:
            a, b = before(k-1, j), before(k+1, j)
            signs.append(-s)
            turn.append(-s)
        columns.append([int(a == v)-int(b == v) for v in vertices[1:]])

    r = range(len(vertices)-1)
    laplacian = [[sum(s*v[i]*v[j] for s, v in zip(signs, columns)) for j in r] for i in r]
    _, det, inv = reduce_matrix(laplacian)
    if abs(det) != 1:
        raise ValueError(f"determinant {abs(det)}, expected one")
    # Block inverse in (1). W columns in the second block contribute
    # their signed incidence columns and an extra -epsilon on the diagonal.
    b = [[(e or 1)*x for x in v] for e, v in zip(turn, columns)]
    out = []
    for i, v in enumerate(b):
        row = [sum(v[j]*inv[j][k] for j in r) for k in r]
        out.append([int(sum(a*c for a, c in zip(row, w)))-(turn[i] if i == j else 0)
                    for j, w in enumerate(b)])
    assert all(row[i] % 2 == 0 for i, row in enumerate(out))
    assert reduce_matrix(out)[0] == len(word)+1-width
    return out


def verify(width, word):
    l = crossing_matrix(width, word)
    other = crossing_matrix(width, word, 0)
    indices = range(len(word))

    def minor(matrix, subset):
        return reduce_matrix([[matrix[i][j] for j in subset] for i in subset])[1]

    def resolved(subset):
        f = bracket["closure"]([x for i, x in enumerate(word) if i not in subset], width)
        z = bracket["evaluate"](f, 0)
        # With straight coefficient scaled to 1, adding i z times
        # the turn coefficient to it contributes the Artin sign.
        sign = prod(1 if word[i] > 0 else -1 for i in subset)
        return tuple(a*sign for a in z)

    base = resolved(())
    assert sum(a*a for a in base) == 1
    tests = [s for k in [1, 2, 3] for s in combinations(indices, k)]
    tests += [tuple(indices), tuple(indices[::2]), tuple(indices[1::2])]
    for subset in tests:
        d = minor(l, subset)
        assert d == minor(other, subset)
        assert resolved(subset) == tuple(d*z for z in base), (word, subset, d)
    print("strands", width, "crossings", len(word), "rank", reduce_matrix(l)[0],
          "resolution checks", len(tests))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("braid", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        verify(2, [1, -1]*2+[1])
        verify(4, [1, -2, 3, -3, 2, -1, 1, 2, 3])
        verify(3, [1, 2]*5)
    elif args.braid:
        for row in crossing_matrix(args.braid[0], args.braid[1:]):
            print(*row)
    else:
        parser.print_help()
