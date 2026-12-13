#!/usr/bin/env python3
"""Evaluate one signed binary form by the subspace formula.

The cost grows as the number of F_2-subspaces in dimension 2g.
See notes/jones-subspace.md.
"""

import argparse
from functools import lru_cache
from pathlib import Path
import runpy


flow = runpy.run_path(str(Path(__file__).with_name("jones-seifert-flow.py")))
one, loop, add, shift, mul, apply, echelon = [
    flow[k] for k in ("one", "loop_squared", "add", "shift", "mul", "apply", "echelon")
]


def spaces(n):
    """Bases in echelon form, by intersection with a fixed hyperplane."""
    if n == 0:
        yield ()
        return
    top = 1 << (n-1)
    for basis in spaces(n-1):
        yield basis
        free = list(range(n-1))
        for x in basis:
            free.remove(x.bit_length()-1)
        for mask in range(1 << len(free)):
            row = top + sum(1 << j for i, j in enumerate(free) if mask >> i & 1)
            yield (*basis, row)


@lru_cache(None)
def coefficient(d, r):
    out = shift(one, 0, (-1)**r * 2**(r*r))
    for j in (*range(0, 2*r, 2), *range(2*r, d)):
        out = mul(out, add(loop, {0: -(1 << j)}))
    return out


def summands(omega, labels):
    for basis in spaces(len(omega)):
        rows = [apply(basis, apply(omega, x)) for x in basis]
        rank = len(echelon(rows)[0])
        assert rank % 2 == 0
        used = tuple(x for x in labels if apply(basis, x))
        yield used, len(basis), rank//2


def evaluate(omega, totals):
    value = {}
    for used, d, r in summands(omega, totals):
        value = add(value, shift(coefficient(d, r), sum(totals[x] for x in used)))
    for _ in range(len(omega)//2):
        value = flow["divide_loop_squared"](value)
    return {k: -v if k % 2 else v for k, v in value.items()}


def self_test():
    assert sum(1 for _ in spaces(4)) == 67
    for form in ([0]*4, [2, 1, 0, 0], [2, 1, 8, 4], [2, 1, 8, 4, 32, 16]):
        total, power = {}, one
        for _, d, r in summands(form, ()):
            total = add(total, coefficient(d, r))
        for _ in range(len(form)-len(echelon(form)[0])//2):
            power = mul(power, loop)
        assert total == power
    for width, braid in [(1, []), (2, [1]*3), (3, [1, -2]*2),
                         (3, [1, 1, 1, -2, 1, -2]),
                         (4, [1, -2, 3]*3), (5, [1, 2, -3, 4]*2)]:
        form, totals = flow["from_braid"](width, braid)
        assert evaluate(form, totals) == flow["evaluate"](form, totals) == flow["direct"](width, braid)
    print("Subspace checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("braid", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.braid:
        form, totals = flow["from_braid"](args.braid[0], args.braid[1:])
        print("Jones coefficients by t exponent", dict(sorted(evaluate(form, totals).items())))
    else:
        parser.print_help()
