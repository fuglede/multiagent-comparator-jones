#!/usr/bin/env python3
"""Compare the handcuff bracket and its two-box knot on four bundled strands.

python3 -S scripts/jones-handcuff.py --self-test
python3 -S scripts/jones-handcuff.py 1 -1 2 2

See notes/jones-handcuff.md. Work in q, with t=q^2.
"""

import argparse
from math import factorial
from pathlib import Path
import runpy


tl = runpy.run_path(str(Path(__file__).with_name("jones-power-test.py")))
add = tl["add_shift"]
delta = {-1: -1, 1: -1}
d3 = {-2: 1, 0: 1, 2: 1}


def mul(f, *factors):
    for g in factors:
        h = {}
        for k, v in g.items():
            add(h, f, k, v)
        f = h
    return f


def power(word, k):
    return word*k if k >= 0 else tl["inverse"](word)*(-k)


def initial():
    # The first and second pairs A,B are connected by the root band.
    # A short turn at each D continues the strand up the fourth wire.
    return {(5, 4, 3, 2, 1, 0, 7, 6): {0: 1}}


def cross(vector, word):
    for c in word:
        step = {x: tl["cap"](x, abs(c)-1) for x in vector}
        vector = tl["advance"](vector, step, 1 if c > 0 else -1)
    return vector


def turn(vector, i, project=False):
    """E_i, or delta*f_2 on positions i,i+1 if project is true."""
    out = {}
    for x, f in vector.items():
        y = tl["cap"](x, i-1)
        if project:
            add(out.setdefault(x, {}), mul(f, delta))
        add(out.setdefault(y, {}), mul(f, delta) if x == y else f,
            sign=-1 if project else 1)
    return {x: f for x, f in out.items() if f}


def close(vector, braid, phase):
    for c in braid:
        j = 2*abs(c)
        vector = cross(vector, power((j, j-1, j+1, j), 1 if c > 0 else -1))
        phase -= 2 if c > 0 else -2
    out = {}
    for x, f in vector.items():
        # Nested turns at the top connect each outgoing pair to its return.
        y = list(x)
        loops = 0
        for i, j in [(1, 2), (5, 6), (0, 3), (4, 7)]:
            if y[i] == j:
                loops += 1
            else:
                y[y[i]], y[y[j]] = y[j], y[i]
        add(out, mul(f, *([delta]*(loops-1))), phase)
    return out


def linking(braid):
    wires = list(range(4))
    total = 0
    for c in braid:
        j = abs(c)-1
        if not 0 <= j < 3:
            raise ValueError(f"invalid generator {c}")
        a, b = wires[j:j+2]
        if a//2 != b//2:
            total += (-1)**(a+b)*(1 if c > 0 else -1)
        wires[j:j+2] = b, a
    if wires != list(range(4)):
        raise ValueError("use a pure four-strand braid")
    assert total % 2 == 0
    return total//2


def jones(a, b, braid):
    vector = cross(initial(), power((1, 2), 3*a)+power((5, 6), 3*b))
    return close(vector, braid, -6*(a+b))


def graph(braid):
    """Two planar triangles and one cleared projector per edge, delta^3 H."""
    vector = turn(initial(), 1, project=True)
    vector = turn(turn(vector, 2), 6)
    vector = turn(turn(vector, 1, project=True), 5, project=True)
    return close(vector, braid, 0)


def verify(a, b, braid):
    if not a or not b:
        raise ValueError("both powers must be nonzero")
    link = linking(braid)
    f = jones(a, b, braid)
    h = graph(braid)
    assert all(k % 2 == 0 for k in f)
    assert sum(c*(-1 if k//2 % 2 else 1) for k, c in f.items()) == 1
    diff = f.copy()
    add(diff, {0: -1})
    lhs = mul(diff, delta, d3, d3)
    rhs = mul(h, {-6*a: 1, 0: -1}, {-6*b: 1, 0: -1})
    assert lhs == rhs, (lhs, rhs)
    for i in range(4):
        value = sum(c*(k//2)**i for k, c in diff.items())
        assert value == (-24*a*b*link*factorial(3) if i == 3 else 0)
    return link, h, {k//2: v for k, v in f.items()}


def self_test():
    for a, b, braid in [(1, 1, ()), (1, 1, (2, 2)), (1, 1, (-2, -2)),
                        (1, -1, (2, 2)), (2, 2, (2,)*4), (2, -2, (-2,)*2),
                        (1, 2, (1, 2, 2, -1)), (-1, 2, (2, 3, 3, -2)),
                        (2, 1, (2, 2, 1, 1, -2, -2, -1, -1))]:
        verify(a, b, braid)
    print("Handcuff checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("numbers", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif len(args.numbers) >= 2:
        a, b, *braid = args.numbers
        link, h, knot = verify(a, b, braid)
        print("Linking number:", link)
        print("delta^3 H by q-exponent:", dict(sorted(h.items())))
        print("Jones by t-exponent:", dict(sorted(knot.items())))
    else:
        parser.print_help()
