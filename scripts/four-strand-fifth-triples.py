"""Exact three-run check for notes/four-strand-fifth-classes.md.

NumPy is optional. Its dot products fit in int64 by the bound below.
Only finite subgroup elements, conjugacy orbits and trace pairings are used.
"""
from collections import Counter
from itertools import product
from math import isqrt

try:
    import numpy as np
except ImportError:
    np = None

Y = 110
P = 1+Y+Y**2+Y**3+Y**4
S = (-Y-pow(Y, -1, P)) % P
TARGET = ((1-Y)*pow(-Y, -3, P)-S*S-S+1) % P
UNIT = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
A = ((Y, 1, 0), (0, 1, 0), (0, 0, 1))
B = ((1, 0, 0), (P-Y, Y, 1), (0, 0, 1))
C = ((1, 0, 0), (0, 1, 0), (0, P-Y, Y))


def mul(x, y):
    return tuple(tuple(sum(u*v for u, v in zip(row, col)) % P for col in zip(*y))
                 for row in x)


def powers(x):
    result = [UNIT]
    for _ in range(4):
        result.append(mul(result[-1], x))
    assert mul(result[4], x) == UNIT
    return result


def group():
    queue = [UNIT]
    info = {UNIT: (0, UNIT)}
    generators = [(g, powers(g)[4]) for g in (A, B)]
    for x in queue:
        exponent, inverse = info[x]
        for g, back in generators:
            z = mul(x, g)
            data = (exponent+1) % 5, mul(back, inverse)
            if z not in info:
                info[z] = data
                queue.append(z)
            assert info[z] == data
    assert len(queue) == 600
    return info


def conjugate(g, x, info):
    return mul(mul(g, x), info[g][1])


def representatives(info):
    todo = {g for g in info if info[g][0] == 0}
    assert len(todo) == 120
    orbits = Counter()
    reps = []
    a = powers(A)
    while todo:
        g = min(todo)
        orbit = {conjugate(x, g, info) for x in a}
        assert orbit <= todo
        todo -= orbit
        orbits[len(orbit)] += 1
        reps.append(g)
    assert orbits == {1: 10, 5: 22}
    return reps


def rows(x, y):
    return tuple(entry for row in mul(x, y) for entry in row)


def verify(left, right, targets):
    # The rows of right are transposes, already ordered to pair with left.
    if np is not None:
        assert 9*(P-1)**2 < 2**63
        matrix = np.asarray(left, dtype=np.int64) @ np.asarray(right, dtype=np.int64).T
        assert not np.any(matrix % P == np.asarray(targets, dtype=np.int64))
    else:
        for (a, b, c, d, e, f, g, h, k), target in zip(right, targets):
            assert all((a*r+b*s+c*t+d*u+e*v+f*w+g*x+h*y+k*z) % P != target
                       for r, s, t, u, v, w, x, y, z in left)


def main():
    assert P == 147753211 and all(P % k for k in range(2, isqrt(P)+1))
    assert pow(Y, 5, P) == 1
    powers(C)
    info = group()
    reps = representatives(info)
    x = mul(C, info[A][1])
    assert mul(A, x) == mul(x, A)
    orbit = {conjugate(g, x, info) for g in info}
    assert len(orbit) == 120
    # In a product of length <= 3 split a nonzero power if needed. The identity
    # can also be represented by three nonzero powers of the same element.
    xp = powers(x)
    sets = list(zip(*(powers(z) for z in orbit)))
    targets = []
    for g in reps:
        folded = g[0][0]+g[1][1]
        target = ((TARGET-folded)*pow(S+1, -1, P)) % P
        targets.extend([target]*len(orbit))
    right = {l: [rows(z, g) for g in reps for z in sets[l]] for l in range(1, 5)}
    right = {l: [tuple(r[j] for j in (0, 3, 6, 1, 4, 7, 2, 5, 8)) for r in rs]
             for l, rs in right.items()}
    count = 0
    for m, n, l in product(range(1, 5), repeat=3):
        if (m, n, l) != min((m, n, l), (n, l, m), (l, m, n)):
            continue
        left = [rows(xp[m], w) for w in sets[n]]
        verify(left, right[l], targets)
        count += 1
    assert count == 24
    print("Fifth root: 120 conjugates, 32 terminal representatives, 24 cyclic triples, no match")


if __name__ == "__main__":
    main()
