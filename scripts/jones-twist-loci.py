#!/usr/bin/env python3
"""All Jones-one exponents on a fixed list of twisting disks.

Start with m adjacent pairs and --base (default empty). Each disk [s,g]
applies the boundary word g, k full twists on ends 1..s, then undoes g.
The k are independent integer variables. Close against (23)...(2m,1).
All indices are in execution order. Example with two triples:
    python3 -S scripts/jones-twist-loci.py '[[3,[2,3]],[3,[2,4,3]]]'
See notes/jones-twist-loci.md for the finite interpolation and size bound.
"""

import argparse
from fractions import Fraction
from itertools import combinations, product
import json
from math import lcm
from pathlib import Path
import runpy

bridge = runpy.run_path(str(Path(__file__).with_name("jones-torelli.py")))
perm, inv = bridge["perm"], bridge["inv"]
add_shift = bridge["rational"]["tl"]["add_shift"]
one = {0: 1}


def mul(a, b):
    out = {}
    for i, c in a.items():
        add_shift(out, b, i, c)
    return out


def vandermonde(nodes):
    d = one
    for i, j in combinations(nodes, 2):
        d = mul(d, {i: 1, j: -1})
    return d


def interpolate(nodes):
    """Coefficients of the Lagrange basis in ascending powers, scaled by V."""
    rows = []
    for i, node in enumerate(nodes):
        others = [x for x in nodes if x != node]
        row = [mul({0: (-1)**i}, vandermonde(others))]
        for j in others:
            new = [{} for _ in range(len(row)+1)]
            for k, p in enumerate(row):
                add_shift(new[k], p, j, -1)
                add_shift(new[k+1], p)
            row = new
        rows.append(row)
    return rows


def orientation(m, base):
    """Orient the knot, recording signs at the boundary after base."""
    labels = list(range(2*m))
    crossings = []
    for c in base:
        i = abs(c)-1
        a, b = labels[i:i+2]
        crossings.append((a, b, 1 if c > 0 else -1))
        labels[i:i+2] = b, a
    s = [2*m-1]+[(i ^ 1)+1 for i in range(2*m-2)]+[0]
    eps = {}
    x = 0
    while x not in eps:
        eps[x], eps[x ^ 1] = 1, -1
        x = labels[s[labels.index(x ^ 1)]]
    if len(eps) != 2*m:
        raise ValueError("the base closure must be a knot")
    w = sum(sign*eps[a]*eps[b] for a, b, sign in crossings)
    e = sum(sign for a, b, sign in crossings)
    return [eps[i] for i in labels], (3*w-e)//2, (-1)**(w % 2)


def normalized(m, base, disks, counts):
    """One direct bracket calculation for interpolation or verification."""
    eps, shift, sign = orientation(m, base)
    word = base
    for (s, g), k in zip(disks, counts, strict=True):
        d = sum(eps[i] for i in perm(2*m, g)[:s])
        twist = tuple(range(1, s))*s
        word += g+bridge["power"](twist, k)+inv(g) if k else ()
        shift += k*(3*d*d-s*(s+2))//2
    raw = bridge["closed_bracket"](m, word)
    assert all((i+shift) % 2 == 0 for i in raw)
    return {(i+shift)//2: sign*c for i, c in raw.items()}


def equation(m, base, disks):
    """Return Laurent coefficients by slope in the exponent variables."""
    eps, _, _ = orientation(m, base)
    nodes = []
    denominator = one
    for s, g in disks:
        d = sum(eps[i] for i in perm(2*m, g)[:s])
        n = [(3*d*d-r*(r+2))//4 for r in range(s % 2, min(s, 2*m-s)+1, 2)]
        nodes.append(n)
        denominator = mul(denominator, vandermonde(n))
    table = {k: normalized(m, base, disks, k)
             for k in product(*(range(len(n)) for n in nodes))}
    for axis, n in enumerate(nodes):
        change = interpolate(n)
        out = {}
        for k, p in table.items():
            for i, node in enumerate(n):
                new = k[:axis]+(node,)+k[axis+1:]
                add_shift(out.setdefault(new, {}), mul(p, change[i][k[axis]]))
        table = out
    add_shift(table.setdefault((0,)*len(nodes), {}), denominator, 0, -1)
    return {s: p for s, p in table.items() if p}, denominator


# Equations are rows (coefficients, constant) giving row dot (x,1) = 0.
def pivot(row):
    return next(i for i, x in enumerate(row) if x)


def reduce_row(row, system):
    for eq in system:
        a = row[pivot(eq)]
        row = tuple(x-a*y for x, y in zip(row, eq))
    return row


def add_row(system, row):
    """Insert a constraint in the rational reduced echelon system."""
    reduced = reduce_row(row, system)
    p = reduced[pivot(reduced)]
    eq = tuple(Fraction(x, p) for x in reduced)
    return tuple(sorted([reduce_row(x, (eq,)) for x in system]+[eq], key=pivot))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def combine(a, u, b, v):
    return tuple(a*x+b*y for x, y in zip(u, v, strict=True))


def bezout(a, b):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    d, x, y = bezout(b, a % b)
    return d, y, x-(a//b)*y


def lattice(n, system):
    """Solve the integer constraints, returning a point and a saturated basis."""
    origin = (0,)*n
    basis = [tuple(row) for row in bridge["eye"](n)]
    for row in system:
        scale = lcm(*(x.denominator for x in row))
        coeff = tuple(int(scale*x) for x in row[:-1])
        rhs = -int(scale*row[-1])-dot(coeff, origin)
        for i in range(1, len(basis)):
            u, v = basis[0], basis[i]
            a, b = dot(coeff, u), dot(coeff, v)
            if b:
                d, x, y = bezout(a, b)
                basis[0] = combine(x, u, y, v)
                basis[i] = combine(-b//d, u, a//d, v)
        first = basis.pop(0)
        step = dot(coeff, first)
        assert step
        if rhs % step:
            return None
        origin = combine(1, origin, rhs//step, first)
    return origin, basis


def restrict(terms, system):
    merged = {}
    for slope, poly in terms.items():
        row = reduce_row(slope+(0,), system)
        add_shift(merged.setdefault(row[:-1], {}), poly, row[-1])
    return {s: p for s, p in merged.items() if p}


def solve(n, terms):
    """Successive leading-degree ties, with canonical affine constraints."""
    stack = [()]
    seen = set()
    hits = []
    while stack:
        system = stack.pop()
        if system in seen:
            continue
        seen.add(system)
        parameterization = lattice(n, system)
        if parameterization is None:
            continue
        remaining = restrict(terms, system)
        if not remaining:
            hits.append((system, parameterization))
            continue
        for (u, a), (v, b) in combinations(remaining.items(), 2):
            # Two groups at the very top must have opposite leading signs.
            i, j = max(a), max(b)
            if a[i]*b[j] < 0:
                row = tuple(x-y for x, y in zip(u, v))+(i-j,)
                stack.append(add_row(system, row))
    # Drop components contained in others, including duplicate isolated points.
    results = []
    for eqs, (origin, basis) in sorted(hits, key=lambda hit: len(hit[0])):
        if any(len(other) < len(eqs) and all(not any(reduce_row(r, eqs)) for r in other)
               for other, _ in hits):
            continue
        results.append({"origin": origin, "basis": basis})
    return results


def self_test():
    assert not solve(1, {(2,): one, (0,): {1: -1}})
    assert solve(1, {(2,): one, (0,): {-6: -1}}) == [{"origin": (-3,), "basis": []}]
    assert solve(2, {(1, 0): one, (0, 1): one, (0, 0): {0: -2}}) == [
        {"origin": (0, 0), "basis": []}]
    # (t^(2x+3y)-t^7)(t^(x+z)-t^(-2)) has two whole planes of zeros.
    planes = solve(3, {(3, 3, 1): one, (2, 3, 0): {-2: -1},
                       (1, 0, 1): {7: -1}, (0, 0, 0): {5: 1}})
    assert len(planes) == 2 and all(len(h["basis"]) == 2 for h in planes)
    for u, b in [((2, 3, 0), 7), ((1, 0, 1), -2)]:
        assert any(dot(h["origin"], u) == b and all(dot(v, u) == 0 for v in h["basis"])
                   for h in planes)
    repeated = (3, (2, 4, 3))
    q, _ = equation(3, (), [repeated, repeated])
    assert solve(2, q) == [{"origin": (0, 0), "basis": [(-1, 1)]}]
    for m, base, disks, counts in (
        (3, (), [(3, (2, 3)), repeated], (-3, 2)),
        (3, (), [repeated, (3, (2, -4, 3))], (1, -2)),
        (4, (), [(4, (2, 4, 6, 3)), (2, (2,))], (3, -1)),
        (4, bridge["from_braid"](4, (1, 2, 3)*3), [(3, (4, -2, 3)), (4, (5,))], (-1, 2)),
        (5, (), [(5, (2, 4, 6, 8, 3, 5, 7, 4, 6, 5))], (-2,)),
        (3, (), [(2, (2,)), (3, (2, 3)), (2, (3,))], (2, -1, 1))
    ):
        q, den = equation(m, base, disks)
        direct = normalized(m, base, disks, counts)
        add_shift(direct, one, 0, -1)
        value = {}
        for slope, poly in q.items():
            add_shift(value, poly, dot(slope, counts))
        assert value == mul(den, direct)
        for h in solve(len(disks), q):
            # Verify equality identically in all free parameters.
            test = {}
            for slope, poly in q.items():
                key = tuple(dot(slope, b) for b in h["basis"])
                add_shift(test.setdefault(key, {}), poly, dot(slope, h["origin"]))
            assert not any(test.values())
    print("Interpolation, integer restrictions, point, line and plane checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--bridges", type=int, default=3, metavar="M")
    parser.add_argument("--base", type=json.loads, default=[])
    parser.add_argument("disks", type=json.loads, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    m = args.bridges

    def valid(word):
        return isinstance(word, list) and all(type(x) is int and 1 <= abs(x) < 2*m for x in word)

    if m < 2 or not valid(args.base) or not isinstance(args.disks, list):
        parser.error("use at least two bridges, a valid base, and a JSON list of disks")
    disks = []
    for d in args.disks:
        if not (isinstance(d, list) and len(d) == 2 and type(d[0]) is int and
                2 <= d[0] < 2*m and valid(d[1])):
            parser.error("use [number of ends, [signed indices from 1 to 2m−1]]")
        disks.append((d[0], tuple(d[1])))
    try:
        terms, _ = equation(m, tuple(args.base), disks)
    except ValueError as err:
        parser.error(str(err))
    print(json.dumps({"Jones-one lattices": solve(len(disks), terms)}, indent=2))


if __name__ == "__main__":
    main()
