#!/usr/bin/env python3
"""Find every generic zero handcuff attachment of one two-arc tangle.

Events run from two inputs to two outputs, with positions starting at 1.
A signed integer is an Artin crossing. ["cup",j] inserts an adjacent pair
at j and ["cap",j] removes one. E.g.
python3 -S scripts/jones-handcuff-tangle.py '[["cup",2],1,1,-3,-3,-3,["cap",2]]'

Uses a doubled diagram contraction and the Gaussian slope descent.
Cost of the contraction depends on the maximum live width.
See notes/jones-handcuff-unique.md.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import runpy


here = Path(__file__).parent
gauss = runpy.run_path(str(here/"jones-handcuff-gaussian.py"))
poly = runpy.run_path(str(here/"jones-periodic-three.py"))
tl, add, shift, mul, delta = [poly[k] for k in ("tl", "add", "shift", "times", "delta")]

straight = (7, 6, 5, 4, 3, 2, 1, 0)
caps = (3, 2, 1, 0, 7, 6, 5, 4)
middle = (7, 2, 1, 4, 3, 6, 5, 0)


def cup(x, i):
    y = tuple(j+2 if j >= i else j for j in x)
    return y[:i]+(i+1, i)+y[i:]


def cap(x, i):
    y = tl["cap"](x, i)
    return tuple(j-2 if j > i else j for j in y[:i]+y[i+2:]), x == y


def insert_turn(vector, i, opening):
    out = {}
    for x, f in vector.items():
        if opening:
            y, loop = cup(x, i), False
        else:
            y, loop = cap(x, i)
        tl["add_shift"](out.setdefault(y, {}), mul(f, delta) if loop else f)
    return {y: f for y, f in out.items() if f}


def divide_loop(z):
    """Solve delta*c(q^2) = z(q) by eliminating the top degree."""
    remainder, c = z.copy(), {}
    floor = min(z, default=0)
    while remainder:
        n = max(remainder)
        if n < floor+2 or n % 2 == 0:
            raise ValueError("middle coefficient not divisible by the loop value")
        c[(n-1)//2] = -remainder[n]
        tl["add_shift"](remainder, delta, n-1, remainder[n])
    return c


def doubled(events):
    """Three projected coordinates in t, with all crossing phases restored."""
    v = {straight: {0: 1}}
    links = (3, 2, 1, 0)  # includes the two fixed input ends
    phase = 0
    for event in events:
        width = len(links)-2
        if type(event) is int:
            op, i = "crossing", abs(event)-1
        elif (isinstance(event, list) and len(event) == 2
              and event[0] in ("cup", "cap") and type(event[1]) is int):
            op, i = event[0], event[1]-1
        else:
            raise ValueError(f"unknown event {event}")
        if i < 0 or i > width-(0 if op == "cup" else 2):
            raise ValueError(f"event {event} out of range at width {width}")
        if op == "crossing":
            def perm(j):
                return 2*i+1-j if i <= j <= i+1 else j

            links = tuple(perm(links[perm(j)]) for j in range(len(links)))
            j = 2*i+2
            sign = 1 if event > 0 else -1
            for k in (j, j-1, j+1, j):
                step = {x: tl["cap"](x, k-1) for x in v}
                v = tl["advance"](v, step, sign)
            phase -= 2*sign
        elif op == "cup":
            links = cup(links, i)
            v = insert_turn(insert_turn(v, 2*i, True), 2*i+1, True)
        else:
            links, loop = cap(links, i)
            if loop:
                raise ValueError("closed component in the input tangle")
            v = insert_turn(insert_turn(v, 2*i+1, False), 2*i, False)
    if len(links) != 4:
        raise ValueError("must end with two outputs")

    def even(key):
        f = shift(v.get(key, {}), phase)
        assert all(k % 2 == 0 for k in f)
        return {k//2: a for k, a in f.items()}

    return even(straight), even(caps), divide_loop(shift(v.get(middle, {}), phase))


h = {-1: 1, 1: 1}
d = {-1: 1, 0: 1, 1: 1}
e = {-2: 1, -1: 1, 0: 1, 1: 1, 2: 1}


def channels(triple):
    a, b, c = triple
    return add(a, mul(d, add(b, c))), add(a, mul(h, c)), a


def evaluate_i(f):
    return gauss["add"](*(gauss["rotate"]((x, 0), k) for k, x in f.items()))


def data(triple):
    a, b, c = triple
    unit = evaluate_i(add(a, b, c))
    assert unit in ((1, 0), (-1, 0))
    return tuple(gauss["mul"](unit, evaluate_i(f)) for f in (a, c))


def turn(u):
    a, b, c = u
    return (mul(h, add(a, mul(d, b), mul(e, c))),
            add(mul(h, a), mul(d, mul(add(h, {0: -1}), b)), shift(mul(e, c), 0, -1)),
            add(mul(h, a), shift(mul(d, b), 0, -1), c))


def twist(u, m):
    return u[0], shift(u[1], -m, -1 if m % 2 else 1), shift(u[2], -3*m)


def move_to_infinity(u, slope):
    """Move the slope to infinity, ignoring common nonzero factors."""
    if slope == "inf":
        return u
    for m in gauss["digits"](slope):
        u = turn(twist(u, -m))
    return u


def analyze(events):
    triple = doubled(events)
    values = data(triple)
    slope = gauss["locate"](values)
    report = {"B": values[0], "C": values[1], "candidate": None, "zero": None}
    if slope is not None:
        report["candidate"] = str(slope)
        u = move_to_infinity(channels(triple), slope)
        assert u[0] and evaluate_i(u[1]) == (0, 0)
        if not u[1]:
            report["zero"] = str(slope)
            report["nonzero_color_four"] = bool(u[2])
    return report


def cable(m):
    """Parallel of the zero-framed (2,m) torus knot, m odd."""
    if m % 2 == 0:
        raise ValueError("two-strand torus knot needs an odd exponent")
    s = 1 if m > 0 else -1
    return ([["cup", 3], ["cup", 4]]+[s*i for i in [2, 1, 3, 2]]*abs(m)
            + [["cap", 4], ["cap", 3]]+[-s]*(2*abs(m)))


def self_test():
    for m in (-5, -1, 0, 1, 4):
        word = [1 if m > 0 else -1]*abs(m)
        triple = doubled(word)
        assert data(triple) == gauss["rational"](m)
        assert channels(triple) == ({2*m: 1}, {m: -1 if m % 2 else 1}, {-m: 1})
        assert analyze(word)["zero"] == str(m)
    assert analyze([["cap", 1], ["cup", 1]])["zero"] == "inf"
    assert analyze([["cup", 1], 2, ["cap", 1]])["zero"] == "0"
    for m, n in [(2, 1), (2, -3), (3, -3), (4, 5)]:
        word = [["cup", 2]]+[1]*m+[3 if n > 0 else -3]*abs(n)+[["cap", 2]]
        x = gauss["rational"](Fraction(-1, m))
        y = gauss["rational"](Fraction(-1, n))
        assert data(doubled(word)) == gauss["turn"](gauss["join"](x, y))
        assert analyze(word)["zero"] == ("2/3" if n == 1 else None)

    # A true specialized zero, rejected by the generic calculation.
    example = analyze(cable(3)+cable(-5))
    assert example["candidate"] == "0" and example["zero"] is None
    try:
        doubled([["cup", 1], ["cap", 1]])
    except ValueError as exc:
        assert "closed component" in str(exc)
    else:
        raise AssertionError("missed a closed component")
    print("Cabled tangle checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("events", nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.events:
        print(json.dumps(analyze(json.loads(args.events))))
    else:
        parser.print_help()
