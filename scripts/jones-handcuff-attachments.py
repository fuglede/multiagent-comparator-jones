#!/usr/bin/env python3
"""Bound the rational summand denominator for one tangle.

The event format is that of jones-handcuff-tangle.py. Supply --slope x
to test a specific rational summand against all rational attachments.
No slope enumeration. See notes/jones-handcuff-attachments.md.
"""

import argparse
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import runpy


tl = runpy.run_path(str(Path(__file__).with_name("jones-handcuff-tangle.py")))
gauss, mul, add, shift, h = [tl[k] for k in ("gauss", "mul", "add", "shift", "h")]
sub = tl["poly"]["sub"]
one = {0: 1}


def norm2(z):
    return sum(a*a for a in z)


def divide(a, b):
    x, y = gauss["mul"](a, (b[0], -b[1]))
    return Fraction(x, norm2(b)), Fraction(y, norm2(b))


def leading(f):
    """Order and first nonzero logarithmic derivative at i, without factorial."""
    if not f:
        return None
    # Distinct exponents give a nonsingular Vandermonde matrix.
    for j in range(len(f)):
        z = tl["evaluate_i"]({k: a*k**j for k, a in f.items()})
        if z != (0, 0):
            return j, z
    raise AssertionError("all moments zero")


def invariant(x):
    b, c = gauss["rational"](x)
    u, v = divide(c, b)
    return 1+u, x+v


def jet(u):
    """For data centered to (1,0), return the required invariant or None."""
    a, b, c = u
    first = leading(sub(b, a))
    diff = leading(sub(b, c))
    if first is None or diff is None or diff[0] != first[0]+1:
        return None
    # h(i exp(s)) = 2i s + O(s^3).
    return divide(diff[1], gauss["mul"]((0, -2*diff[0]), first[1]))


def bound(u, values):
    """Give necessary conditions on attachment pairs for a real tangle."""
    (x, y), (a, b) = values
    n, dot = x*x+y*y, x*a+y*b
    if n == 0:
        return {"case": "only infinity" if not u[1] else "none"}
    if dot:
        if n == 1:
            return {"case": "none"}
        # Round sqrt(n) upwards to avoid floating point.
        q = 38*(n+isqrt(n-1)+1)//(9*abs(dot))
        return {"case": "area", "max_denominator": q} if q else {"case": "none"}
    if n != 1:
        return {"case": "unbounded by this method"}
    m = x*b-y*a
    assert gauss["twist"](values, m) == ((1, 0), (0, 0))
    u = tl["twist"](u, m)
    if u[0] == u[1] == u[2]:
        return {"case": "all", "test_offset": -m}
    target = jet(u)
    if target is None:
        return {"case": "none"}
    q = isqrt(38**2 // (9**2 * norm2(target)))
    if q < 1:
        return {"case": "none"}
    return {"case": "jet", "max_denominator": q, "test_offset": -m,
            "required_invariant": [str(z) for z in target]}


def rational_channels(x):
    u = one, {}, {}
    for m in reversed(list(gauss["digits"](x))):
        u = tl["twist"](tl["turn"](u), m)
    return u


def test(u, values, x):
    if all(k % 2 == 0 for k in values[0]) and x.denominator % 2 == 0:
        raise ValueError("the sum has a closed component")
    data = gauss["join"](values, gauss["rational"](x))
    y = gauss["locate"](data)
    if y is None:
        return {"candidate": None, "zero": None}
    product = tuple(mul(f, g) for f, g in zip(u, rational_channels(x)))
    a, b, c = tl["move_to_infinity"](product, y)
    assert a
    if b:
        return {"candidate": str(y), "zero": None}
    return {"candidate": str(y), "zero": str(y), "nonzero_color_four": bool(c)}


def analyze(events, slope=None):
    triple = tl["doubled"](events)
    u, data = tl["channels"](triple), tl["data"](triple)
    result = bound(u, data)
    if slope is not None:
        result["test"] = test(u, data, slope)
    return result


def self_test():
    assert analyze([1, 1]) == {"case": "all", "test_offset": 2}
    assert analyze(tl["cable"](3)) == {"case": "none"}
    example = analyze(tl["cable"](3)+tl["cable"](-5), Fraction(0))
    assert example["test"] == {"candidate": "0", "zero": None}
    assert analyze([["cap", 1], ["cup", 1]])["case"] == "only infinity"
    half = [["cup", 2], 1, 3, ["cap", 2]]
    assert analyze(half, Fraction(0))["test"]["zero"] == "1/2"

    # Formal Laurent inputs with an engineered zero. These need not
    # be skeins of any tangle. Use different depths of contact at i.
    for j, r in enumerate(["0", "1/2", "1/3", "2/7", "-3/8", "17/29"]):
        x = Fraction(r)
        _, b, c = rational_channels(x)
        s = tl["move_to_infinity"](({}, b, {}), x)[1]
        z = tl["move_to_infinity"](({}, {}, c), x)[1]
        for _ in range(j+2):
            s, z = mul(s, h), mul(z, h)
        u = one, add(one, z), sub(one, s)
        assert jet(u) == invariant(x)
        u = tl["twist"](u, j)
        data = gauss["rational"](j)
        result = bound(u, data)
        assert result["case"] == "jet" and result["max_denominator"] >= x.denominator
        assert test(u, data, x) == {"candidate": str(x+j), "zero": str(x+j),
                                    "nonzero_color_four": True}
    print("Rational attachment checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--slope", type=Fraction)
    parser.add_argument("events", nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.events:
        print(json.dumps(analyze(json.loads(args.events), args.slope)))
    else:
        parser.print_help()
