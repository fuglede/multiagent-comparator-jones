#!/usr/bin/env python3
"""Bound all Jones-one words on two specified circles, using no word search.

Input two preparatory braids on six ends. A letter means --step positive
full twists on 123 between its preparation and the inverse preparation.
Start at (12)(34)(56), close at (16)(23)(45). Counts may have either sign.
See notes/jones-two-triple-length.md.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import runpy

two = runpy.run_path(str(Path(__file__).with_name("jones-two-triple-twists.py")))
gaps, three, loci = two["gaps"], two["three"], two["loci"]
# Pairs (a,b) represent a+b*q in Z[q]/(1+q+q^2) at a primitive cube root.
zero = (0, 0)
roots = ((1, 0), (0, 1), (-1, -1))
sixth = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))


def add(*xs):
    return sum(a for a, b in xs), sum(b for a, b in xs)


def scale(k, x):
    return k*x[0], k*x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def bar(x):
    return x[0]-x[1], -x[1]


def norm(x):
    a, b = x
    return a*a-a*b+b*b


def at_cube(poly):
    return add(*(scale(c, roots[i % 3]) for i, c in poly.items()))


def divide(poly):
    """Exact division by Phi_3(q) for Laurent polynomials."""
    if not poly:
        return {}
    low = min(poly)
    f = dict(poly)
    result = {}
    while f:
        d = max(f)-2
        assert d >= low
        result[d] = f[d+2]
        gaps["tl"]["add_shift"](f, {0: 1, 1: 1, 2: 1}, d, -result[d])
    return result


def primitive(pair):
    assert any(pair)
    while True:
        u = tuple(map(at_cube, pair))
        if u != (zero, zero):
            return u
        pair = tuple(map(divide, pair))


def input_data(a, b):
    uv = tuple(tuple(three["vector"](i, g)[-1] for g in (a, b)) for i in (0, 3))
    coherent = tuple(int(len({x % 2 for x in loci["perm"](6, g)[:3]}) == 1)
                     for g in (a, b))
    h = gaps["act"](gaps["dp"], gaps["inv"](b)+tuple(a))[-1]
    return uv, coherent, at_cube(h)


def slopes(uv, coherent, p):
    """Linear constraints on the two signed totals for a Jones-one word."""
    rows = []
    if p % 2 == 0:
        data = []
        for u, v, parity in zip(*uv, coherent):
            y = gaps["times"](gaps["S"], gaps["times"](u, {-i: c for i, c in v.items()}))
            assert all(i % 2 == 0 for i in y)
            neg = sum(c*(-1)**((i//2) % 2) for i, c in y.items())
            x, z = add(*(scale(c, sixth[(i//2) % 6]) for i, c in y.items()))
            data.append((2*parity-neg, 2*parity-x, -z))
        rows.extend(zip(*data))
    if p % 4 == 0:
        rows.append(coherent)
    return [r for r in rows if r != (0, 0)]


def independent(a, b):
    return a[0]*b[1] != a[1]*b[0]


def act(u, shear, i, k):
    out = list(u)
    out[1-i] = add(u[1-i], scale(k, mul(shear[i], u[i])))
    return tuple(out)


def reduce_end(u, shear):
    """Minimize each changed coordinate over integral multiples of its step."""
    word = []
    while True:
        for i in (0, 1):
            if u[i] == zero:
                continue
            step = mul(shear[i], u[i])
            size = norm(step)
            twice = norm(add(step, u[1-i]))-size-norm(u[1-i])
            k = (size-twice)//(2*size)
            if k:
                changed = act(u, shear, i, k)
                if norm(changed[1-i]) < norm(u[1-i]):
                    word.append((i, k))
                    u = changed
                    break
        else:
            return u, word


def wedge(u, v, shear):
    """sqrt(C) times det(bar(V),U) in the symmetrically scaled coordinates."""
    return add(*(mul(shear[1-i], mul(bar(v[i]), u[1-i])) for i in (0, 1)))


def permits(square, offset, slope):
    """sqrt(square) <= sqrt(offset) + slope, all inputs nonnegative."""
    x = square-offset-slope*slope
    return x <= 0 or x*x <= 4*offset*slope*slope


def length_bound(a, b, p):
    uv, coherent, h = input_data(a, b)
    if not all(any(pair) for pair in uv):
        return {"result": "every word gives Jones one by a common zero"}
    c = 3*p*p*norm(h)
    if c < 9:
        return {"C": c, "result": "outside the shear bound"}
    shear = tuple(scale(p, mul((-1, -2), x)) for x in (bar(h), h))
    assert mul(*shear) == (-c, 0)
    u, v = map(primitive, uv)
    rows = slopes(uv, coherent, p)
    rank2 = bool(rows and any(independent(r, rows[0]) for r in rows))
    charge = any(coherent) and not rank2 and all(independent(r, coherent) for r in rows)
    left, r = reduce_end(u, shear)
    right, l = reduce_end(v, shear)
    axes = sum(zero in side for side in (left, right))
    for side in (left, right):
        assert all(not coherent[i] or side[i] != zero for i in (0, 1))
    constant = wedge(u, v, shear)
    if charge:
        adjust = sum(coherent[i]*k for i, k in r)-sum(coherent[i]*k for i, k in l)
        constant = add(constant, (2*c*adjust, 0))
    offset = norm(constant)
    slope = 2*c if charge else 0
    size = 1
    for side in (left, right):
        size *= min(norm(x) for x in side if x != zero)
    square = Fraction(c*(c-4)**2*size, 16)
    n = 2
    while permits(square, offset, slope*n):
        square *= Fraction((c-2)**2, c)
        n += 1
    bound = n-1+axes+len(r)+len(l)
    out = {"C": c, "coherent": coherent, "linear constraints": rows,
           "charge forced zero": not charge,
           "input reduction": [("AB"[i], k) for i, k in r],
           "output reduction": [("AB"[i], k) for i, k in l],
           "axis powers": axes, "middle length bound": n-1,
           "reduced length bound": bound}
    if (rank2 and bound < 4) or (bound == 1 and all(all(pair) for pair in uv)):
        out["result"] = "only the freely trivial word gives Jones one"
    else:
        out["result"] = "length bounded"
    return out


def reduces_identically(labels, lattice):
    """Free reduction using integer affine coefficients in the lattice parameters."""
    out = []
    for label, f in zip(labels, zip(lattice["origin"], *lattice["basis"])):
        if out and out[-1][0] == label:
            f = tuple(x+y for x, y in zip(out.pop()[1], f))
        if any(f):
            out.append((label, f))
    return not out


def all_words(a, b, p, bound):
    """Use one full twist for interpolation, then multiply all slopes by p."""
    result = {}
    trivial = True
    for first in (0, 1):
        labels = "".join("AB"[(first+j) % 2] for j in range(bound))
        disks = [(3, a if x == "A" else b) for x in labels]
        terms, _ = loci["equation"](3, (), disks)
        scaled = {tuple(p*j for j in slope): f for slope, f in terms.items()}
        result[labels] = loci["solve"](bound, scaled)
        trivial &= all(reduces_identically(labels, h) for h in result[labels])
    return {"Jones-one lattices": result, "all freely trivial": trivial}


def check_derivative(a, b, p, word):
    uv, coherent, h = input_data(a, b)
    c = 3*p*p*norm(h)
    assert c
    shear = tuple(scale(p, mul((-1, -2), x)) for x in (bar(h), h))
    u, v = (tuple(map(at_cube, pair)) for pair in uv)
    y = u
    for i, k in word:
        y = act(y, shear, i, k)
    delta = add(wedge(y, v, shear), scale(-1, wedge(u, v, shear)))
    charge = sum(coherent[i]*k for i, k in word)
    disks = [(3, (a, b)[i]) for i, k in word]
    poly = loci["normalized"](3, (), disks, [p*k for i, k in word])
    derivative = at_cube({2*j: j*z for j, z in poly.items()})
    assert scale(c, derivative) == scale(3*p, add((2*c*charge, 0), scale(-1, delta)))
    if poly == {0: 1}:
        bound = length_bound(a, b, p)
        if "reduced length bound" in bound:
            assert len(two["reduced"](word)) <= bound["reduced length bound"]
    if p % 2 == 0:
        neg = sum(i*z*(-1)**(i % 2) for i, z in poly.items())
        sixth_jet = add(*(scale(i*z, sixth[i % 6]) for i, z in poly.items()))
        rows = slopes(uv, coherent, p)
        if p % 4 == 0 and any(coherent):
            rows.pop()
        assert [x for x in (neg, *sixth_jet) if x] == [
            v for row in rows if (v := 3*p*sum(k*row[i] for i, k in word))]


def self_test():
    for a, b, p, word in (
        ((), (2, 4, 3), 2, [(1, 2), (0, -1), (1, -1)]),
        ((3,), (3, 2, 4, 3), 2, [(0, 2), (1, 1)]),
        ((3,), (3, 2, 4, 3), 1, [(1, -1), (0, 1)]),
        ((3, 2, 4, -3), (2, 4, 3), 4, [(1, -1), (0, 1)]),
        ((3, 2, 4, -3), (2, 5, 4, -3), 2, [(0, 2), (1, -1), (0, 1)])
    ):
        check_derivative(a, b, p, word)
    assert primitive(({0: 1, 1: 1, 2: 1}, {})) == ((1, 0), zero)
    a, b = (3, 2, 4, -3), (2, 4, 3)
    assert length_bound(a, b, 1)["reduced length bound"] == 2
    assert all_words(a, b, 1, 2)["all freely trivial"]
    assert not all_words((3,), (3, 2, 4, 3), 2, 3)["all freely trivial"]
    assert reduces_identically("ABA", {"origin": (1, 0, -1), "basis": [(2, 0, -2)]})
    print("Cubic shears, both linear tests, axis powers, cyclotomic division and lattices passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--step", type=int, default=2)
    parser.add_argument("--solve", action="store_true",
                        help="also interpolate all words (exponential in the length bound)")
    for name in ("A", "B"):
        parser.add_argument(name, type=json.loads, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.step <= 0 or not all(isinstance(prep, list)
                                 and all(type(i) is int and 1 <= abs(i) <= 5 for i in prep)
                                 for prep in (args.A, args.B)):
        parser.error("give two preparations on six ends and a positive step")
    a, b, p = tuple(args.A), tuple(args.B), args.step
    result = length_bound(a, b, p)
    if args.solve and "reduced length bound" in result:
        result.update(all_words(a, b, p, result["reduced length bound"]))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
