#!/usr/bin/env python3
"""All three-braids repeated in each gap of a cyclic tangle stack.

Use a tangle with nonzero three-through coefficient. Enter boundary
crossings in execution order as in jones-periodic-three.py, or import
analyze(a, m) with unphased blocks in y=-t. See notes/jones-periodic-gap.md.
"""

import argparse
import json
from pathlib import Path
import runpy

singular = runpy.run_path(str(Path(__file__).with_name("jones-singular-powers.py")))
(base, three, loci, add, sub, mul, shift, one, trace, det, times, braid, power,
 rational, normalize, scale, s) = (singular[k] for k in (
    "base", "three", "loci", "add", "sub", "mul", "shift", "one", "trace",
    "det", "times", "braid", "power", "rational", "normalize", "scale", "s"))
g = base["den"]
g2 = mul(g, g)
unit = (0, 0, 0)


def raised(a, p):
    b = one
    for _ in range(p):
        b = mul(a, b)
    return b


def convolve(left, right):
    terms = {}
    for u, f in left.items():
        for v, h in right.items():
            key = tuple(x+y for x, y in zip(u, v, strict=True))
            terms[key] = add(terms.get(key, {}), mul(f, h))
    return terms


def equation(a, m, p, parity):
    """Clear (y-1)^(2p). Variables are i, j and (h-parity)/2."""
    assert p in (2, 3) and parity in (0, 1)
    b = {(i-1, j-1, 0): f for (i, j), f in base["trace_terms"](m).items()}
    terms = convolve(b, b)
    if p == 3:
        terms = convolve(terms, b)
    for (i, j, _), f in (b if p == 3 else {unit: one}).items():
        key = (i-1, j-1, 0)
        terms[key] = add(terms[key], shift(mul(mul(f, det(m)), mul(g2, g2)), 0, -p))
    terms[unit] = sub(terms[unit], raised(g2, p))
    terms[-p, -p, -6*p] = shift(mul(s, raised(mul(a, g2), p)),
                                -3*p*parity, (-1)**(p*parity))
    return {key: f for key, f in terms.items() if f}


def completed(a, m, i, j, h):
    n = times(times(braid(power((1,), j)), m), braid(power((2,), i)))
    return shift(a, -i-j-3*h, (-1)**(h % 2)), scale(n, -i-j)


def direct(a, m, p, point):
    alpha, n = completed(a, m, *point)
    block = n
    for _ in range(1, p):
        block = times(n, block)
    return add(trace(block), mul(s, raised(alpha, p)))


def restriction(terms, origin, basis):
    out = {}
    for slope, f in terms.items():
        key = tuple(loci["dot"](slope, step) for step in basis)
        out[key] = add(out.get(key, {}), shift(f, loci["dot"](slope, origin)))
    return {key: f for key, f in out.items() if f}


def fixed_offset(a, m, p):
    """Solve with the phase already adjusted for one choice of orientations."""
    ans = []
    for parity in range(1 if p == 2 else 2):
        terms = equation(a, m, p, parity)
        for hit in loci["solve"](3, terms):
            assert not restriction(terms, hit["origin"], hit["basis"])
            i, j, k = hit["origin"]
            origin = (i, j, 2*k+parity)
            basis = [(x, y, 2*z) for x, y, z in hit["basis"]]
            assert direct(a, m, p, origin) == one
            assert len(basis) <= 1
            if basis:
                x, y, z = basis[0]
                if x+y == 0:
                    assert not z and times(m, braid((2,))) == times(braid((1,)), m)
                else:
                    assert x == y or not x*y
                    assert x+y == p*(x+y+3*z)
                    alpha, n = completed(a, m, *origin)
                    assert trace(n) == one
                    assert shift(det(n), 0, p) == mul(s, raised(alpha, p))
            ans.append(dict(origin=origin, basis=basis))
            if p == 2:
                # The central sign disappears after squaring.
                ans.append(dict(origin=(i, j, 2*k+1), basis=basis))
    return ans


def solve(a, m, p):
    table = base["offsets"](m, mul(s, a))
    ans = []
    for e in sorted(set(table.values())):
        for hit in fixed_offset(shift(a, -e), scale(m, -e), p):
            ans.extend(base["parities"](hit, table, e))
    return ans


def analyze(a, m):
    if not a:
        raise ValueError("zero through coefficient, use the separate zero-through tests")
    out = {"periods": {}}
    if sum(a.values()):
        return {**out, "obstruction": "nonzero through coefficient at t=-1"}
    data = normalize(a, m)
    if data is None:
        return {**out, "obstruction": "nonprimitive specialization at t=-1"}
    a, m, u, v, _ = data
    out.update(U=u, V=v, matrix_order="V R^i L^j Z^h U",
               intertwines=times(m, braid((2,))) == times(braid((1,)), m))
    if not det(m):
        return {**out, "obstruction": "identically zero determinant"}
    for p in (2, 3):
        if all(c % p == 0 for f in (a, det(m)) for c in f.values()):
            out["periods"][p] = solve(a, m, p)
    if not out["periods"]:
        out["obstruction"] = "through coefficient or determinant survives at each prime"
    return out


def self_test():
    for word in ((2, 3), (2, 4, 3)):
        raw = word+(1, 2)*6+base["inv"](word)+(5, -4, 2, -1, 2)
        a0, m0 = rational(1, raw)
        assert not analyze(a0, m0)["periods"]
        a, m, u, v, _ = normalize(a0, m0)
        table = base["offsets"](m, mul(s, a))
        assert len(set(table.values())) > 1
        for i, j, h in ((0, 0, 0), (1, -3, 1), (-2, 1, -2), (-3, 4, -1)):
            gap = v+power((2,), i)+power((1,), j)+power((1, 2)*3, h)+u
            moves = raw+gap[::-1]
            winding, writhe = three["oriented"](1, moves)
            assert winding == 1
            expected = three["blocks"](1, moves, writhe)
            e = table[i % 2, j % 2]
            aa, mm = shift(a, -e), scale(m, -e)
            alpha, n = completed(aa, mm, i, j, h)
            for actual, poly in zip((alpha, trace(n), det(n)), expected, strict=True):
                assert actual == {k: c*(-1)**(k % 2) for k, c in poly.items()}
            for p in (2, 3):
                terms = equation(aa, mm, p, h % 2)
                value = restriction(terms, (i, j, h//2), ()).get((), {})
                assert value == mul(raised(g2, p), sub(direct(aa, mm, p, (i, j, h)), one))

    # Formal matrices with infinite families. No geometric realization assumed.
    for p in (2, 3):
        a = {1: p, 0: -p}
        c = shift(mul(s, raised(g, p)), 0, p**(p-1))
        m = [[sub(one, c), shift(mul(s, raised(g, p-1)), 0, -p**(p-1))],
             [mul(g, c), c]]
        assert det(m) == c and trace(m) == one
        rows = fixed_offset(a, m, p)
        assert any(row["origin"] == unit and row["basis"] for row in rows)
        for r in (-3, 0, 2):
            assert direct(a, m, p, (0, 3*p*r, (1-p)*r)) == one
    print("Gap phases, powered equations and formal line fixtures passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--start", choices=three["names"], default="12")
    parser.add_argument("moves", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        if any(not 1 <= abs(i) <= 5 for i in args.moves):
            parser.error("boundary generators are signed indices 1 through 5")
        a, m = rational(three["names"].index(args.start), tuple(args.moves))
        if not a:
            parser.error("the through coefficient is zero, see notes/jones-zero-through.md")
        print(json.dumps(analyze(a, m), indent=2))
