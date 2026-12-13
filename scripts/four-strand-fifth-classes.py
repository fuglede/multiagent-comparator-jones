"""One finite field certificate for notes/four-strand-fifth-classes.md.

Matrices are the two original Burau blocks, with no interpolation or
choice of three-braid normal form. All operations use integers modulo 2801.
"""
from collections import Counter
from itertools import product
from math import isqrt

P = 2801
Y = 7
S = (-Y-pow(Y, -1, P)) % P
TARGET = ((1-Y)*pow(-Y, -3, P)) % P


def identity(n):
    return tuple(tuple(int(j == k) for j in range(n)) for k in range(n))


def generator(n, k):
    if n == 2 and k == 2:
        k = 0
    rows = list(identity(n))
    rows[k] = tuple((Y*(int(j == k)-int(j == k-1))+int(j == k+1)) % P
                    for j in range(n))
    return tuple(rows)


def mul(a, b):
    return tuple(tuple(sum(u*v for u, v in zip(row, col)) % P for col in zip(*b))
                 for row in a)


def times(x, y):
    return (x[0]+y[0]) % 5, mul(x[1], y[1]), mul(x[2], y[2])


UNIT = (0, identity(3), identity(2))
A, B, C = [(1, generator(3, k), generator(2, k)) for k in range(3)]


def powers(x):
    result = [UNIT]
    for _ in range(4):
        result.append(times(result[-1], x))
    assert times(result[-1], x) == UNIT
    return result


def group():
    queue = [UNIT]
    found = {UNIT}
    for x in queue:
        for y in (A, B):
            z = times(x, y)
            if z not in found:
                found.add(z)
                queue.append(z)
    assert len(queue) == 600
    return queue


def representatives(elements):
    # Multiplication on both sides by powers of A can be moved to the other piece.
    a = powers(A)
    todo = set(elements)
    reps = []
    sizes = Counter()
    for x in elements:
        if x not in todo:
            continue
        orbit = {times(times(u, x), v) for u, v in product(a, repeat=2)}
        assert orbit <= todo
        todo -= orbit
        sizes[len(orbit)] += 1
        reps.append(x)
    assert not todo and sizes == {5: 10, 25: 22}
    return reps


def flattened(x, transpose):
    def entries(m):
        return [v for row in (zip(*m) if transpose else m) for v in row]
    return tuple([v*(S+1) % P if transpose else v for v in entries(x[1])]+entries(x[2]))


def main():
    assert all(P % k for k in range(2, isqrt(P)+1))
    assert Y != 1 and pow(Y, 5, P) == 1
    assert times(A, C) == times(C, A)
    powers(B)
    c = powers(C)
    elements = group()
    reps = representatives(elements)
    right = [[] for _ in range(5)]
    for h in elements:
        for v in c:
            y = times(h, v)
            right[y[0]].append(flattened(y, True))
    assert [len(r) for r in right] == [600]*5
    totals = Counter()
    for g, u in product(reps, c):
        x = times(g, u)
        a = flattened(x, False)
        for b in right[-x[0] % 5]:
            # tr(XY) = sum_ij X_ij Y_ji in each block.
            value = (S*S+S-1 + sum(i*j for i, j in zip(a, b))) % P
            totals[value] += 1
    assert sum(totals.values()) == 96000 and totals[TARGET] == 0
    print(f"Fifth root: {len(reps)} double cosets, {len(totals)} trace values, target {TARGET} absent")


if __name__ == "__main__":
    main()
