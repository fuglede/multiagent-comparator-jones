#!/usr/bin/env python3
"""Recover the unique HOMFLY remainder of degree at most two in z².

Supply the ordinary Jones polynomial as a JSON dictionary of t-exponents.
The answer is the full HOMFLY polynomial if canonical genus is at most
two. See notes/jones-homfly-lift.md for the variable conventions.
"""

import argparse
import json
from pathlib import Path
import runpy


poly = runpy.run_path(str(Path(__file__).with_name("jones-periodic-three.py")))
add, sub, mul, shift = [poly[k] for k in ("add", "sub", "times", "shift")]
one = {0: 1}
u = {1: 1, 0: -2, -1: 1}


def quotient(f, g):
    """Exact Laurent division by a polynomial monic at the upper end."""
    out = {}
    high, low = max(g), min(g)
    assert g[high] == 1
    floor = min(f, default=0)-low
    while f:
        n = max(f)
        k = n-high
        if k < floor:
            raise ValueError(f"inexact division by {g}")
        out[k] = f[n]
        f = sub(f, shift(g, k, f[n]))
    return out


def reconstruct(v):
    w = quotient(sub(v, one), mul(u, add(u, {0: 3})))
    even = {k//2: a for k, a in w.items() if not k % 2}
    odd = {k//2: a for k, a in w.items() if k % 2}
    b = quotient(odd, {0: 1, -1: 1})
    c = add(even, shift(b, 0, 2))
    # Coefficients of 1, z², z⁴. Here u as a dictionary also
    # represents x+x^(-1)-2 in the output variable x=v².
    return add(one, mul(u, c)), sub(mul(u, b), c), sub({}, b)


def specialize(p):
    out = {}
    for coeff in reversed(p):
        out = add(mul(out, u), {2*k: a for k, a in coeff.items()})
    return out


def self_test():
    trefoil = ({1: 2, 2: -1}, {1: 1}, {})
    figure = ({1: 1, 0: -1, -1: 1}, {0: -1}, {})
    cinquefoil = ({2: 3, 3: -2}, {2: 4, 3: -1}, {2: 1})
    assert specialize(trefoil) == {1: 1, 3: 1, 4: -1}
    assert specialize(cinquefoil) == {2: 1, 4: 1, 5: -1, 6: 1, 7: -1}
    assert reconstruct(one) == (one, {}, {})
    for p in (trefoil, figure, cinquefoil):
        for r in (p, tuple({-k: a for k, a in row.items()} for row in p)):
            assert reconstruct(specialize(r)) == r
    connected = tuple(add(*(mul(trefoil[j], figure[i-j]) for j in range(i+1)))
                      for i in range(3))
    assert reconstruct(mul(specialize(trefoil), specialize(figure))) == connected
    print("HOMFLY reconstruction checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("polynomial", nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.polynomial:
        v = {int(k): a for k, a in json.loads(args.polynomial).items() if a}
        print(json.dumps({2*i: row for i, row in enumerate(reconstruct(v)) if row}))
    else:
        parser.print_help()
