#!/usr/bin/env python3
"""A local test for all repetitions and all closing three-braids.

See notes/jones-zero-through-powers.md. No enumeration of braid words.
For a fixed tangle the power bound is general, the stronger local test
is sufficient only. The built-in certificate covers all six clipped
tangles from Bigelow's original commutator.
"""

from itertools import combinations
from pathlib import Path
import runpy

base = runpy.run_path(str(Path(__file__).with_name("jones-zero-through-closures.py")))
times, braid, add, shift, one, trace, inv = (
    base[k] for k in ("times", "braid", "add", "shift", "one", "trace", "inv"))


def binomial(k, j):
    """Integer k, including negative values."""
    out = 1
    for i in range(j):
        out = out*(k-i)//(i+1)
    return out


def jet(f, r):
    """First r+1 coefficients at y=1."""
    return [sum(c*binomial(k, i) for k, c in f.items()) for i in range(r+1)]


def power_bound(m):
    """Return a bound on n>=2, or None in the rank-one recurrence case."""
    determinant = base["determinant"](m)
    if not determinant:
        return None
    if abs(sum(trace(m).values())) != 1:
        return 1
    m = conjugate(m)
    degrees = [k for row in m for f in row for k in f]
    width = max(degrees)-min(degrees)
    order = 0
    while sum(c*binomial(k, order) for k, c in determinant.items()) == 0:
        order += 1
    assert order > 0
    return (50*width+22)//order


def conjugate(m):
    """Put a signed integral rank-one idempotent into diagonal form."""
    sign = sum(trace(m).values())
    assert abs(sign) == 1
    m = [[shift(f, 0, sign) for f in row] for row in m]
    _, u, _ = base["normalize"](m)
    m = times(times(braid(u), m), braid(inv(u)))
    # Its image is now the first coordinate, but the kernel can be tilted.
    (a, b), bottom = base["integral"](m)
    assert a == 1 and bottom == [0, 0]
    v = base["power"]((1,), b)
    m = times(times(braid(v), m), braid(inv(v)))
    assert base["integral"](m) == [[1, 0], [0, 0]]
    e, _ = base["equation"](m)
    return [[shift(f, -e) for f in row] for row in m]


def minor(cols, rows):
    x, y, z = ([v[i] for i in rows] for v in cols)
    return sum(x[i]*(y[i-2]*z[i-1]-z[i-2]*y[i-1]) for i in range(3))


def local_test(normal, p=11, r=4):
    """All residue classes of jets, with a Jacobian at the trivial solution."""
    assert p > r+1 and all(p % i for i in range(2, p))
    assert base["integral"](normal) == [[1, 0], [0, 0]]
    # In a normalized power M^n with n >= 2 the omitted through
    # contribution has a double zero at -1, even in the singular case.
    offsets = set(base["offsets"](times(normal, normal)).values())
    assert 0 in offsets

    def reduce(f):
        return {k: a % p for k, a in f.items() if k <= r and a % p}

    def convert(m):
        return [[reduce(dict(enumerate(jet(f, r)))) for f in row] for row in m]

    def product(m, n):
        return [[reduce(f) for f in row] for row in times(m, n)]

    def powers(m):
        seq = [base["identity"]]
        for _ in range(p):
            seq.append(product(seq[-1], m))
        return seq

    m, right, left = (powers(convert(x)) for x in
                      (normal, base["generators"][2], base["generators"][1]))
    # Modulo (p,x^(r+1)), M^p is the projector on the unit eigenvalue.
    proj = m[p]
    assert product(proj, proj) == proj
    assert right[p] == left[p] == base["identity"]
    unit = [product(proj, x) for x in m]
    central = [reduce(dict(enumerate(jet({k: 1}, r)))) for k in range(2*p)]

    def residual(n, i, j, correction=0):
        g = product(right[i], left[j])
        return reduce(base["sub"](trace(product(unit[n], g)), central[(i+j+correction) % p]))

    # Lagrange derivative at 0 on nodes 0,...,r+1. The constant value is zero.
    assert not residual(0, 0, 0)
    cols = []
    for axis in range(3):
        vec = {}
        for k in range(1, r+2):
            u = tuple(k if a == axis else 0 for a in range(3))
            weight = (-1)**(k+1)*binomial(r+1, k)*pow(k, -1, p)
            vec = reduce(add(vec, shift(residual(*u), 0, weight)))
        cols.append([vec.get(i, 0) for i in range(1, r+1)])
    rank_three = any(minor(cols, rows) % p for rows in combinations(range(r), 3))
    if not rank_three:
        return False, cols
    # The first coefficient is linear. Solve it for one of the variables.
    slope = [c[0] for c in cols]
    if not any(slope):
        return False, cols
    pivot = next(i for i, a in enumerate(slope) if a)
    a, b = [i for i in range(3) if i != pivot]
    for correction in offsets:
        for i in range(p):
            for j in range(p):
                u = [0, 0, 0]
                u[a], u[b] = i, j
                u[pivot] = (correction-i*slope[a]-j*slope[b])*pow(slope[pivot], -1, p) % p
                value = residual(*u, correction)
                assert not value.get(1)
                if (correction or i or j) and not value:
                    return False, cols
    return True, cols


def certificate():
    for s, r in base["disjoint"]():
        a, raw = base["tangle"](base["bigelow"], s, r)
        assert not a
        m = base["convert"](raw)
        assert base["determinant"](m)
        assert base["solve"](a, raw)["lattices"] == []
        if power_bound(m) == 1:
            assert sum(trace(m).values()) == 0
            print(f"cup {s}, cap {r}: integral trace zero")
            continue
        normal = conjugate(m)
        assert set(base["offsets"](times(normal, normal)).values()) == {0}
        ok, columns = local_test(normal)
        assert ok
        d = minor(columns, (0, 1, 2)) % 11
        assert d == {(1, 4): 3, (4, 1): 9}[s, r]
        v = normal
        for n in range(2, 5):
            v = times(v, normal)
            e, terms = base["equation"](v)
            assert not e and not base["loci"]["solve"](2, terms)
        print(f"cup {s}, cap {r}: columns {columns}, minor {d}, no small powers")
    print("All six tangles excluded for every positive power and closing braid.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    certificate()
