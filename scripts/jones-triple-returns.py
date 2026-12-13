#!/usr/bin/env python3
"""Check arbitrary words returning to a fixed triple on a bridge sphere.

Preparations are signed boundary braids on six points. Index 0 is the
fixed circle, selected by --axis. The others have indices 1, 2, ...
A word is a list of [index, signed full twist count] in execution order.
Use input (12)(34)(56) and close against (16)(23)(45).
See notes/jones-triple-returns.md.
"""

import argparse
from fractions import Fraction
import json
from math import isqrt
from pathlib import Path
import runpy

length = runpy.run_path(str(Path(__file__).with_name("jones-two-triple-length.py")))
gaps, loci = length["gaps"], length["loci"]
zero, add, mul, bar, norm, scale, at_cube = (
    length[name] for name in ("zero", "add", "mul", "bar", "norm", "scale", "at_cube"))
epsilon = (-1, -2)


def data(preps):
    u, v, parity = [], [], []
    for g in preps:
        u.append(at_cube(gaps["three"]["vector"](0, g)[-1]))
        v.append(at_cube(gaps["three"]["vector"](3, g)[-1]))
        parity.append(int(len({x % 2 for x in loci["perm"](6, g)[:3]}) == 1))
    w = [gaps["act"](gaps["dp"], gaps["inv"](g)) for g in preps]
    h = [[at_cube(gaps["act"](t, g)[-1]) for t in w] for g in preps]
    assert all(row[i] == zero and all(a == bar(h[j][i]) for j, a in enumerate(row))
               for i, row in enumerate(h))
    return u, v, parity, h


def threshold(u, v, h):
    other = range(1, len(u))
    if u[0] == zero or v[0] == zero or any(h[i][0] == zero for i in other):
        return None, None
    d = [norm(z) for z in h[0]]
    ratio = max([Fraction(norm(x[i]), 3*d[i]*norm(x[0])) for x in (u, v) for i in other]
                + [Fraction(norm(h[i][j]), 3*d[i]*d[j]) for i in other for j in other])
    a = max(4, (16+isqrt(36**2*ratio.numerator//ratio.denominator))//7)
    if (7*a-16)**2 < 36**2*ratio:
        a += 1
    assert (7*a-16)**2 >= 36**2*ratio and (a == 4 or (7*a-23)**2 < 36**2*ratio)
    return a, ratio


def derivative(u, v, parity, h, word):
    x = list(u)
    d = zero
    for i, k in word:
        d = add(d, scale(3*k, add((2*parity[i], 0), mul(bar(v[i]), x[i]))))
        change = mul(scale(k, epsilon), x[i])
        x = [add(z, mul(change, row[i])) for z, row in zip(x, h)]
    return d


def check(preps, word=None):
    u, v, parity, h = data(preps)
    a, ratio = threshold(u, v, h)
    out = {"coherent": parity, "minimum return magnitude": a}
    if a is not None:
        out["H squared"] = str(ratio)
        out["overlap norms with fixed circle"] = [norm(z) for z in h[0][1:]]
    if word is not None:
        word = list(length["two"]["reduced"](word))
        valid = (a is not None and len(word) >= 3 and len(word) % 2 == 1
                 and all((i == 0 and abs(k) >= a) if j % 2 == 0 else i != 0
                         for j, (i, k) in enumerate(word)))
        d = derivative(u, v, parity, h, word)
        if valid:
            lower = 3*abs(word[-1][1])
            for (_, b), (_, c) in zip(word[:-1:2], word[1::2]):
                lower *= 2*abs(b*c)
            assert lower**2 <= 64*norm(d)
        out.update({"meets return theorem": valid, "Euler at q cubed one": d,
                    "certified Jones different from one": d != zero})
    return out


def self_test():
    preps = [(2, 4, 3), (), (3,), (3, 2, 4, 3), (3, 2, 4, -3), (2, 3), (4, 3)]
    result = check(preps)
    assert result["H squared"] == "1/3" and result["minimum return magnitude"] == 6
    for word in (
        [(0, 6), (1, 1), (0, -6)],
        [(0, -6), (2, 1), (0, 7), (4, -2), (0, -6)],
        [(0, 6), (5, -2), (0, 6), (6, -1), (0, -6), (3, 1), (0, 6)],
        [(4, -2), (6, 1), (3, -1), (2, 1), (0, 1)]
    ):
        result = check(preps, word)
        disks = [(3, preps[i]) for i, k in word]
        poly = loci["normalized"](3, (), disks, [k for i, k in word])
        assert at_cube({2*j: j*c for j, c in poly.items()}) == result["Euler at q cubed one"]
    assert check(preps, [(0, 10**20), (3, -2), (0, -10**20)])["meets return theorem"]
    assert check([(), (3,)])["minimum return magnitude"] is None
    print("Return threshold, signed powers, derivative lower bound and Laurent checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--axis", type=json.loads, default=[2, 4, 3])
    parser.add_argument("--word", type=json.loads)
    parser.add_argument("preparations", type=json.loads, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if not isinstance(args.preparations, list) or not args.preparations:
        parser.error("give a nonempty list of circle preparations")
    preps = [args.axis]+args.preparations
    if not all(isinstance(g, list) and all(type(i) is int and 1 <= abs(i) <= 5 for i in g)
               for g in preps):
        parser.error("use lists of signed indices on six ends")
    if args.word is not None and not (
            isinstance(args.word, list) and all(
                isinstance(s, list) and len(s) == 2 and type(s[0]) is int
                and 0 <= s[0] < len(preps) and type(s[1]) is int for s in args.word)):
        parser.error("use [index, count] pairs with index 0 for the fixed circle")
    print(json.dumps(check(preps, args.word), indent=2))


if __name__ == "__main__":
    main()
