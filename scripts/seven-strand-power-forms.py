#!/usr/bin/env python3
"""Exact leading principal minors for the two 14-dimensional state spaces.

Run from any directory. The Gram variable is d, and univariate polynomials
are coefficient tuples in increasing degree. See notes/jones-small-power-blocks.md.
"""

from pathlib import Path
from runpy import run_path


states = run_path(str(Path(__file__).with_name("jones-power-test.py")))["states"]


def loops(a, b):
    """Count circles in the gluing, returning -1 for loss of free ends."""
    unseen = set(range(len(a)))
    count = 0
    while unseen:
        todo = [next(iter(unseen))]
        free = [0, 0]
        while todo:
            i = todo.pop()
            if i not in unseen:
                continue
            unseen.remove(i)
            for k, x in enumerate((a, b)):
                if x[i] < 0:
                    free[k] += 1
                else:
                    todo.append(x[i])
        if free == [0, 0]:
            count += 1
        elif free != [1, 1]:
            return -1
    return count


def trim(p):
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def sub(a, b):
    p = list(a) + max(0, len(b) - len(a)) * [0]
    for i, x in enumerate(b):
        p[i] -= x
    return trim(p)


def mul(a, b):
    p = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p[i + j] += x * y
    return trim(p)


def div(a, b):
    assert b and b[-1] == 1
    p = list(a)
    out = [0] * (1 + len(a) - len(b))
    for k in reversed(range(len(out))):
        out[k] = p[k + len(b) - 1]
        for j, y in enumerate(b):
            p[k + j] -= out[k] * y
    return trim(out), trim(p)


def exact(a, b):
    u, v = div(a, b)
    assert not v
    return u


def gram_entry(a, b):
    degree = loops(a, b)
    return (0,) * degree + (1,) if degree >= 0 else ()


def minors(j):
    """Bareiss elimination without pivoting yields the successive minors."""
    basis = list(states(7, j))
    basis.sort(key=lambda x: tuple(k for k in reversed(range(7)) if 0 <= x[k] < k))
    assert len(basis) == 14
    gram = [[gram_entry(a, b) for a in basis] for b in basis]
    last = (1,)
    yield last
    while gram:
        pivot = gram[0][0]
        assert pivot and pivot[-1] == 1
        yield pivot
        gram = [[exact(sub(mul(entry, pivot), mul(a[0], x)), last)
                 for entry, x in zip(a[1:], gram[0][1:])] for a in gram[1:]]
        last = pivot


# d, d^2-1, d^2-2, d^2-3, d^4-3d^2+1.
FACTORS = [(0, 1), (-1, 0, 1), (-2, 0, 1), (-3, 0, 1), (1, 0, -3, 0, 1)]


def exponents(a):
    assert a
    fs = []
    for f in FACTORS:
        m = 0
        while True:
            u, rem = div(a, f)
            if rem:
                break
            a = u
            m += 1
        fs.append(m)
    assert a == (1,)
    return fs


def signatures(j):
    powers = [exponents(x) for x in minors(j)]
    assert all(f[0] % 2 == i * j % 2 for i, f in enumerate(powers))
    if j == 3:
        # First five states are exactly the width-six fully paired states
        # with a free point appended.
        assert [f[:3] for f in powers[1:6]] == [
            [3, 0, 0], [4, 1, 0], [5, 2, 0], [4, 4, 0], [5, 4, 1]]
        assert all(not any(f[3:]) for f in powers[1:6])
    table = []
    # In order of increasing positive d. The last factor has positive
    # roots with squares (3 +/- sqrt(5))/2.
    for a, b, c, z in [(-1, -1, -1, 1), (-1, -1, -1, -1), (1, -1, -1, -1),
                       (1, 1, -1, -1), (1, 1, -1, 1), (1, 1, 1, 1)]:
        signs = [a**i * b**k * c**l * z**m for _, i, k, l, m in powers]
        table.append(sum(x * y for x, y in zip(signs, signs[1:])))
    return table


if __name__ == "__main__":
    for j, expected in [(2, [-2, 2, 4, 4, 12, 14]), (3, [0, -2, 4, 12, 14, 14])]:
        result = signatures(j)
        assert result == expected
        print(f"j={j}, signatures {result}")
