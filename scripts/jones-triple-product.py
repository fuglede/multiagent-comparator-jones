#!/usr/bin/env python3
"""Check a product of conjugated even powers of full twists on triples.

Give each factor as [k, g], with g a boundary word in execution order.
Starting from (12)(34)... on 2m points, do g, 2k full twists on 123,
then undo g. Close with (23)(45)...(2m,1). For example
    python3 -S scripts/jones-triple-product.py '[[7,[2,4,3]],[-1,[2,3]]]'
No word is expanded in the exponents k for the derivative tests.
"""

import argparse
import json
from pathlib import Path
import runpy

bridge = runpy.run_path(str(Path(__file__).with_name("jones-torelli.py")))
inv, perm = bridge["inv"], bridge["perm"]
twist = (1, 2)*3
unit = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def evaluate(bracket, shift, derivative):
    """At -1, then in the integral basis 1,ζ at the sixth root."""
    a, b, c = 0, 0, 0
    for degree, coeff in bracket.items():
        assert degree % 2 == 0
        e = degree//2 + shift
        if derivative:
            coeff *= e
        a += coeff if e % 2 == 0 else -coeff
        x, y = unit[e % 6]
        b += x*coeff
        c += y*coeff
    return (a, b, c)


def coherent(m, g):
    return len({x % 2 for x in perm(2*m, g)[:3]}) == 1


def derivatives(m, factors):
    a, b, c = 0, 0, 0
    charge = 0
    data = []
    for k, g in factors:
        same = coherent(m, g)
        v = bridge["closed_bracket"](m, g+twist+inv(g))
        u, x, y = evaluate(v, 3 if same else -3, False)
        assert (x, y) in ((1, 0), (-1, 0), (1, -2), (-1, 2), (3, 0), (-3, 0))
        assert m != 3 or (x, y) != (-3, 0)
        data.append({"coherent": same, "k": k, "V(−1)": u, "V(ζ)": [x, y]})
        charge += k*int(same)
        a += 3*k*(4*int(same)-1+u)
        b += 3*k*(4*int(same)-1+x)
        c += 3*k*y
    result = {"one twist each": data, "Euler at −1": a, "Euler at ζ": [b, c]}
    if all(k % 2 == 0 for k, g in factors):
        result["Euler at i"] = 12*charge
    if a or b or c or result.get("Euler at i", 0):
        result["result"] = "Jones polynomial differs from one"
    else:
        result["result"] = "inconclusive"
    return result


def self_test():
    for m, factors in (
        (3, [(1, (2, 4, 3))]),
        (3, [(2, (2, 3)), (-1, (1, 2, -3, 4)), (1, (2, -3))]),
        (3, [(-2, (2, 4, 3)), (4, (4, 3)), (-2, (2, 4, -3))]),
        (4, [(1, (2, -4, 3, 5)), (2, (1, 2, 5, 6, 4, 3))]),
        (5, [(-1, (4, -5, 6, 3, -2)), (1, (2, 4, 3))])
    ):
        result = derivatives(m, factors)
        whole, shift = (), 0
        for k, g in factors:
            whole += g+bridge["power"](twist, 2*k)+inv(g)
            shift += (6 if coherent(m, g) else -6)*k
        poly = bridge["closed_bracket"](m, whole)
        a, b, c = evaluate(poly, shift, True)
        assert a == result["Euler at −1"] and [b, c] == result["Euler at ζ"]
        if "Euler at i" in result:
            jet = [0, 0]
            for i, v in poly.items():
                e = i//2+shift
                jet[e % 2] += e*v*(-1)**((e//2) % 2)
            assert jet == [result["Euler at i"], 0]
    assert derivatives(3, [(10**12, (2, 4, 3))])["Euler at i"] == 12*10**12
    print("Both root derivatives and the fourth-root charge passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--bridges", type=int, default=3, metavar="M")
    parser.add_argument("factors", type=json.loads, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    m = args.bridges
    if m < 3 or not isinstance(args.factors, list):
        parser.error("use at least three bridges and a JSON list of factors")
    factors = []
    for f in args.factors:
        if not (isinstance(f, list) and len(f) == 2 and type(f[0]) is int and f[0]
                and isinstance(f[1], list)
                and all(type(x) is int and 1 <= abs(x) < 2*m for x in f[1])):
            parser.error("use [nonzero integer, [signed indices from 1 to 2m−1]]")
        factors.append((f[0], tuple(f[1])))
    print(json.dumps(derivatives(m, factors), indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
