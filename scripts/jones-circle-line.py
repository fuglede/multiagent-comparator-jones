#!/usr/bin/env python3
"""Check a proposed Jones-one line and its multivariable support.

The braid specifies the diagram. Signed totals and rates are in order
of increasing nonzero label, as printed when rates are omitted.
Changes in total writhe are twice the indicated rates per step.
See notes/jones-parallel-circles.md. No search over twist parameters.
"""

import argparse
from math import gcd
from pathlib import Path
import runpy


flow = runpy.run_path(str(Path(__file__).with_name("jones-seifert-flow.py")))
one, loop, add, shift, mul = [flow[k] for k in ("one", "loop_squared", "add", "shift", "mul")]


def insert(out, key, f):
    total = add(out.get(key, {}), f)
    if total:
        out[key] = total
    else:
        out.pop(key, None)


def expansion(omega, base, rates):
    """Expand D^g V in the variables for additional twists at active sites."""
    labels = sorted(base)
    assert set(labels) == set(rates)
    powers = [one]
    for _ in omega:
        powers.append(mul(powers[-1], loop))
    # First the coefficients of the included/excluded state sum.
    sets = [frozenset(x for j, x in enumerate(labels) if mask >> j & 1)
            for mask in range(1 << len(labels))]
    weights = [powers[flow["exponent"](omega, base.keys()-s)] for s in sets]
    # Subset inversion in place, then specialize all base factors.
    for j in range(len(labels)):
        bit = 1 << j
        for mask in range(1 << len(labels)):
            if mask & bit:
                weights[mask] = add(weights[mask], shift(weights[mask ^ bit], 0, -1))
    out = {}
    for sites, weight in zip(sets, weights):
        if weight:
            active = frozenset(x for x in sites if rates[x])
            insert(out, active, shift(weight, sum(base[x] for x in sites)))
    return out, powers[len(omega)//2]


def identity(poly, rates, target):
    groups = {}
    for sites, f in poly.items():
        insert(groups, sum(rates[i] for i in sites), f)
    return groups == {0: target}


def odd_coefficient(poly, rates, rank):
    """Return the odd rank and [h^(rank-d)] P(1+h,-1)."""
    divisor = gcd(*rates.values())
    odd = {x for x in rates if (rates[x]//divisor) % 2}
    d = len(flow["echelon"](odd)[0])
    total = 0
    for sites, f in poly.items():
        sign = (-1)**len(sites & odd)
        for k, v in f.items():
            choose = 1
            for j in range(rank-d):
                choose = choose*(k-j)//(j+1)
            total += sign * v * choose
    return d, total


def check_smoothing(width, braid, select):
    """Compare the leading coefficient to a direct link determinant."""
    omega, base = flow["from_braid"](width, braid)
    rows = flow["interlacement"](flow["gauss_word"](width, braid))
    basis = flow["echelon"](rows)[0]
    labels = [flow["restrict"](row, basis) for row in rows]
    odd = sorted({labels[j] for j in select} - {0})
    rates = {i: (3 if i in odd else 2) for i in base}
    poly, _ = expansion(omega, base, rates)
    d, value = odd_coefficient(poly, rates, len(omega))
    weight = 0
    for mask in range(1 << len(odd)):
        subset = [x for j, x in enumerate(odd) if mask >> j & 1]
        if len(flow["echelon"](subset)[0]) == d:
            weight += (-2)**(len(subset)-d)
    assert weight > 0
    for order in (odd, odd[::-1]):
        keep = flow["echelon"](order)[0]
        omit = [labels.index(order[i]) for i in keep]
        resolved = [a for i, a in enumerate(braid) if i not in omit]
        tl = flow["tl"]
        z = tl["evaluate"](tl["closure"](resolved, width), 0)
        assert value**2 == 4**d * weight**2 * sum(a*a for a in z)


def reduce_columns(poly, rates):
    rates = {i: a for i, a in rates.items() if a}
    steps = []
    while True:
        columns = {}
        for i in sorted(rates):
            column = tuple(s for s in poly if i in s)
            if not column:
                steps.append(("invisible", i))
                break
            if column in columns:
                j = columns[column]
                rates[j] += rates[i]
                steps.append(("merge", i, j, rates[j]))
                if not rates[j]:
                    del rates[j]
                break
            columns[column] = i
        else:
            return steps, poly, rates
        del rates[i]
        out = {}
        for sites, f in poly.items():
            insert(out, frozenset(sites.intersection(rates)), f)
        poly = out


def self_test():
    check_smoothing(2, [1]*3, [0, 1, 2])
    check_smoothing(2, [1, 1, -1], [1])
    check_smoothing(3, [1, -2]*2, [0])
    check_smoothing(3, [1, 1, 1, -2, 1, -2], [0, 2, 5])
    check_smoothing(4, [1, -2, 3]*3, [0, 1, 3, 5, 6])
    for width, braid in [(2, [1, 1, -1]), (3, [1, -2]*2),
                         (3, [1, 1, 1, -2, 1, -2])]:
        omega, base = flow["from_braid"](width, braid)
        rates = {i: (-1)**i * i for i in base}
        poly, target = expansion(omega, base, rates)
        assert not identity(poly, rates, target)
        assert not reduce_columns(poly, rates)[0]  # full support
        actual = flow["direct"](width, braid)
        x_poly = {k: -v if k % 2 else v for k, v in actual.items()}
        assert identity(poly, dict.fromkeys(base, 0), mul(target, x_poly))
    # The two fixed singleton crossings of opposite signs cancel.
    omega, base = flow["from_braid"](2, [1, 1, -1])
    rates = dict.fromkeys(base, 0)
    rates[min(i for i in base if base[i] == 1)] = 1
    poly, target = expansion(omega, base, rates)
    assert identity(poly, rates, target)
    assert not reduce_columns(poly, rates)[2]
    # Rank three of four, with the opposite pair forced by the second jet.
    omega, base = flow["from_braid"](5, [1, 2, 1, -3, -2, 4, -3, 4])
    rates = {1: 0, 5: 1, 8: -1, 10: 1}
    poly, target = expansion(omega, base, rates)
    assert identity(poly, rates, target)
    assert odd_coefficient(poly, rates, len(omega)) == (3, 0)
    steps, _, rest = reduce_columns(poly, rates)
    assert steps == [("merge", 10, 8, 0), ("invisible", 5)] and not rest
    # Formal tests of the reduction only. No knot realization assumed.
    unit = {frozenset(): one}
    formal = {**unit, frozenset([1]): one, frozenset([2, 3]): {0: -1}}
    rates = {1: 2, 2: 1, 3: 1}
    assert identity(formal, rates, one)
    assert len(reduce_columns(formal, rates)[2]) == 2
    merged = {**unit, frozenset([1, 2]): one, frozenset([1, 2, 3]): {0: -1}}
    steps, _, rest = reduce_columns(merged, {1: 1, 2: -1, 3: 2})
    assert steps[0][0] == "merge" and list(rest) == [3]
    print("Crossing circle checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("braid", nargs="*", type=int)
    parser.add_argument("--base", nargs="+", type=int)
    parser.add_argument("--rates", nargs="+", type=int)
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    if not args.braid:
        return parser.print_help()
    omega, base = flow["from_braid"](args.braid[0], args.braid[1:])
    labels = sorted(base)
    if args.base is not None:
        if len(args.base) != len(labels) or any((a-base[i]) % 2 for i, a in zip(labels, args.base)):
            parser.error("base must have one total of the original parity per label")
        base = dict(zip(labels, args.base))
    print("Labels", labels)
    print("Base totals", [base[i] for i in labels])
    if args.rates is None:
        return
    if len(args.rates) != len(labels) or not any(args.rates):
        parser.error("supply one rate per label with at least one nonzero")
    rates = dict(zip(labels, args.rates))
    poly, target = expansion(omega, base, rates)
    valid = identity(poly, rates, target)
    d, leading = odd_coefficient(poly, rates, len(omega))
    assert not valid or not leading
    print("Primitive odd-rate rank", d, "of", len(omega))
    print("Odd-rate obstruction coefficient", leading)
    print("Jones one on the whole line", valid)
    steps, reduced, remaining = reduce_columns(poly, rates)
    assert valid == identity(reduced, remaining, target)
    print("Polynomial reductions", steps)
    print("Remaining rates", remaining)
    if remaining:
        print("Only finitely many parameters can give unknots.")
    else:
        print("The column test is inconclusive about knot type.")


if __name__ == "__main__":
    main()
