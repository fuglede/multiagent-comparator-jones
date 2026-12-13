#!/usr/bin/env python3
"""Compute R_D(-1,-x-x^-1) from one cut diagram by an integer determinant.

Input: odd cut width and JSON list in execution order. Signed integers
are crossings, ["cup",j] inserts a new pair starting at j (one-based),
["cap",j] removes that pair of positions. All examples close as knots.

python3 -S scripts/jones-annular-determinant.py 3 '[1,2]' --period 5
python3 -S scripts/jones-annular-determinant.py 3 '[["cup",3],2,-3,["cap",4],1]'
See notes/jones-annular-determinant.md.
"""

import argparse
from fractions import Fraction
from math import factorial
from pathlib import Path
import json
import runpy


def determinant(matrix):
    """Integer Bareiss elimination, including the singular case."""
    a = [list(row) for row in matrix]
    n = len(a)
    sign, den = 1, 1
    for i in range(n):
        k = next((j for j in range(i, n) if a[j][i]), None)
        if k is None:
            return 0
        if k != i:
            a[i], a[k] = a[k], a[i]
            sign *= -1
        for j in range(i+1, n):
            for l in range(i+1, n):
                a[j][l], r = divmod(a[j][l]*a[i][i]-a[j][i]*a[i][l], den)
                assert not r
        den = a[i][i]
    return sign*den


def fox(width, events):
    """Linear maps for the seam colors, with the cap constraints below."""
    if width <= 0 or width % 2 == 0:
        raise ValueError("the cut width must be positive and odd")
    n = width+sum(e[0] == "cup" for e in events if not isinstance(e, int))

    def basis(i):
        return [int(i == j) for j in range(n)]

    rows = list(map(basis, range(width)))
    constraints = []
    k = width
    for event in events:
        if isinstance(event, int):
            op, j = "cross", abs(event)-1
        else:
            op, j = event[0], event[1]-1
        if j < 0 or j > len(rows)-(0 if op == "cup" else 2):
            raise ValueError(f"{event} is out of range at width {len(rows)}")
        if op == "cup":
            rows[j:j] = [basis(k), basis(k)]
            k += 1
        elif op == "cap":
            constraints.append([a-b for a, b in zip(rows[j], rows[j+1])])
            del rows[j:j+2]
        elif op == "cross" and isinstance(event, int):
            a, b = rows[j:j+2]
            if event > 0:
                rows[j:j+2] = [[2*x-y for x, y in zip(a, b)], a]
            else:
                rows[j:j+2] = [b, [2*y-x for x, y in zip(a, b)]]
        else:
            raise ValueError(f"unrecognized event {event}")
    if len(rows) != width:
        raise ValueError("input and output widths differ")
    return rows, constraints


def annular(width, events):
    """F_D(x) in a sparse exponent map, with the knot sign fixed mod 4."""
    rows, constraints = fox(width, events)

    def evaluate(x):
        top = [[int(i == j)-x*a for j, a in enumerate(row)] for i, row in enumerate(rows)]
        return determinant(top+constraints)

    # Divide by 1-x at the nodes x=0,-1,...,-(W-1) then interpolate.
    data = []
    for i in range(width):
        val, rem = divmod(evaluate(-i), 1+i)
        if rem:
            raise ValueError("failed constant-color factor")
        data.append(val)
    poly, basis = [0]*width, [1]
    for i in range(width):
        h, rem = divmod(data[0], (-1)**i*factorial(i))
        assert not rem
        for k, v in enumerate(basis):
            poly[k] += h*v
        basis = [x+i*y for x, y in zip([0]+basis, basis+[0])]
        data = [y-x for x, y in zip(data, data[1:])]
    if sum(poly) % 2 == 0:
        raise ValueError("annular closure is disconnected")
    assert poly == poly[::-1]
    sign = 1 if sum(poly) % 4 == 1 else -1
    return {i-width//2: sign*v for i, v in enumerate(poly) if v}


def cyclic(f, n):
    """The norm, as a polynomial in x^n. Use the power sums of its roots."""
    if n < 1:
        raise ValueError("the period must be positive")
    d = max(f)
    lead = f[d]
    a = [Fraction(f.get(d-i, 0), lead) for i in range(2*d+1)]
    powers = [2*d]
    for k in range(1, 2*d*n+1):
        u = k*a[k] if k <= 2*d else 0
        powers.append(-u-sum(a[j]*powers[k-j] for j in range(1, min(k-1, 2*d)+1)))
    out = [Fraction(lead**n*(-1)**(d*(n-1)))]
    for k in range(1, 2*d+1):
        out.append(-sum(out[k-j]*powers[n*j] for j in range(1, k+1))/k)
    assert all(v.denominator == 1 for v in out)
    return {d-i: int(v) for i, v in enumerate(out) if v}


def self_test():
    # Independent contractions on standard TL state spaces for small tangles.
    base = runpy.run_path(str(Path(__file__).with_name("jones-zero-through-closures.py")))
    tl, add, shift, one = [base[k] for k in ("tl", "add", "shift", "one")]

    def direct(w, events):
        result = {}
        for j in range(w//2+1):
            tr = {}
            for state in tl["states"](w, j):
                states = {state: one}
                for e in events:
                    step = {}
                    for a, f in states.items():
                        if isinstance(e, int):
                            b = tl["cap"](a, abs(e)-1)
                            step[a] = add(step.get(a, {}), f)
                            if b is not None and b != a:
                                step[b] = add(step.get(b, {}), shift(f, 1 if e > 0 else -1))
                        else:
                            op, k = e[0], e[1]-1
                            if op == "cup":
                                b = tuple(i+2 if i >= k else i for i in a)
                                b = b[:k]+(k+1, k)+b[k:]
                            else:
                                b = tl["cap"](a, k)
                                if b is None or b == a:
                                    continue
                                b = base["strip"](b, k)
                            step[b] = add(step.get(b, {}), f)
                    states = {a: f for a, f in step.items() if f}
                tr = add(tr, states.get(state, {}))
            h = w//2-j
            # [2h+2]/[2] corresponds to exponents h,h-2,...,-h of -x.
            for k in range(-h, h+1, 2):
                result[k] = add(result.get(k, {}), shift(tr, 0, (-1)**(k % 2)))
        evaluated = {k: tuple(sum(c*(-1)**((j//2) % 2) for j, c in f.items() if j % 2 == z)
                              for z in (0, 1)) for k, f in result.items()}
        real = {k: a+b for k, (a, b) in evaluated.items() if a or b}
        assert all(not a for a, b in evaluated.values()) or all(not b for a, b in evaluated.values())
        sign = 1 if sum(real.values()) % 4 == 1 else -1
        return {k: sign*v for k, v in real.items()}

    def cup(k):
        return "cup", k

    def cap(k):
        return "cap", k

    samples = [
        (1, []), (3, [1, 2]), (3, [1, -2]), (5, [1, 2, -3, 4]),
        (3, [cap(2), cup(1)]), (5, [cap(3), cap(1), cup(2), cup(2)]),
        (5, [cap(1), cup(4)]), (7, [cap(1), cup(6)]),
        (3, [cup(3), 2, -3, cap(4), 1]),
        (3, [cup(2), 1, -2, 4, -3, cap(3), 1]),
    ]
    for w, events in samples:
        f = annular(w, events)
        assert f == direct(w, events)
        for n in (2, 3, 5):
            g = cyclic(f, n)
            assert max(g) == max(f)
            if sum(g.values()) % 2:
                assert g == direct(w, events*n) == annular(w, events*n)
    assert annular(3, [1, 2]) == {-1: 1, 0: -1, 1: 1}
    assert cyclic(annular(3, [cup(3), 2, -3, cap(4), 1]), 3) == {-1: 8, 0: 9, 1: 8}
    print("Annular determinant, independent diagram traces, and cyclic norms passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("width", nargs="?", type=int)
    parser.add_argument("events", nargs="?", type=json.loads)
    parser.add_argument("--period", type=int, default=1)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.width is None or args.events is None:
        parser.error("provide both width and events")
    else:
        f = annular(args.width, args.events)
        g = cyclic(f, args.period)
        print(json.dumps({"base": f, "lift": g, "evaluation_at_one": sum(g.values())}, indent=2))
