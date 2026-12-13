#!/usr/bin/env python3
"""Evaluate the specialized two-channel data used by the handcuff test.

Example: python3 -S scripts/jones-handcuff-gaussian.py '["turn",["sum","1/2","1/3"]]'
Rational leaves are strings. An integer can be used as an integral leaf.
A sum is horizontal. The remaining operations are ["turn",piece] and
["twist",integer,piece]. Each complex number is an exact pair of integers.
"""

import argparse
from fractions import Fraction
from math import gcd
import json


def add(*args):
    return sum(a for a, _ in args), sum(b for _, b in args)


def mul(a, b):
    x, y = a
    u, v = b
    return x*u-y*v, x*v+y*u


def rotate(z, m):
    return mul(z, ((1, 0), (0, 1), (-1, 0), (0, -1))[m % 4])


def turn(data):
    b, c = data
    return add((1, 0), rotate(add(b, c), 2)), c


def twist(data, m):
    b, c = data
    return rotate(b, m), rotate(add(c, mul((0, -m), b)), m)


def join(left, right):
    b, c = left
    d, e = right
    return mul(b, d), add(mul(b, e), mul(c, d))


cap = (0, 0), (0, 0)


def rational(r):
    if r == "inf":
        return cap
    r = Fraction(r)
    powers = []
    while True:
        m = round(r)
        powers.append(m)
        if r == m:
            break
        r = 1/(m-r)
    data = cap
    for m in reversed(powers):
        data = twist(turn(data), m)
    return data


def evaluate(expr):
    if isinstance(expr, (str, int)):
        return rational(expr)
    op, *args = expr
    if op == "sum" and len(args) >= 2:
        data = evaluate(args[0])
        for arg in args[1:]:
            data = join(data, evaluate(arg))
        return data
    if op == "turn" and len(args) == 1:
        return turn(evaluate(args[0]))
    if op == "twist" and len(args) == 2 and type(args[0]) is int:
        return twist(evaluate(args[1]), args[0])
    raise ValueError(f"invalid expression {expr}")


def invariants(data):
    (x, y), (a, b) = data
    norm2 = x*x+y*y
    area = -norm2-x*a-y*b
    return norm2, area


def small_rationals():
    """The entire finite base of the estimates after translation and reflection."""
    count = 0
    for q in range(2, 13):
        for p in range(1, q//2+1):
            if gcd(p, q) != 1:
                continue
            n, g = invariants(rational(Fraction(p, q)))
            a = 10*g+5*n
            assert 10000*n >= 282**2 and a >= 0
            if q % 2:
                assert n >= 16 and (5*a)**2 >= 42**2*n
            count += 1
    return count


def self_test():
    count = small_rationals()
    assert count == 23
    x = evaluate(["sum", "1/2", "1/3"])
    assert invariants(x) == (136, 28)
    assert invariants(turn(x))[0] > 0
    y = evaluate(["turn", ["sum", "1/3", "-1/3"]])
    for z in [x, y, join(x, y), join(y, y)]:
        assert turn(turn(z)) == z
        assert twist(twist(z, 5), -5) == z
        w = z
        for _ in range(3):
            w = turn(twist(w, 1))
        assert w == z
        n, g = invariants(z)
        assert n > 0 and g > 0 and 100*g*g > 361*n
    print(f"Gaussian checks passed, including {count} small fractions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("expression", nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.expression:
        data = evaluate(json.loads(args.expression))
        n, g = invariants(data)
        print("B, C:", data)
        print("N squared, G:", n, g)
        print("Nonzero middle scalar at i:", n > 0)
        print("All slopes excluded by area alone:", g > 0 and 100*g*g > 361*n)
    else:
        parser.print_help()
