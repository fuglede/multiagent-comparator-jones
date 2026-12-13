#!/usr/bin/env python3
"""Leading derivative obstruction for a specified diagram of repeated pairs.

Use one-based chord labels, twice each in cyclic order.
Example: python3 scripts/jones-pair-intersections.py 1 2 1 3 2 4 3 4 --weights 1 1 -4 2
The Fourier calculation takes space exponential in the number of chords.
See notes/jones-pair-intersections.md for the graph test and proof.
"""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path
import runpy


def adjacency(word, size):
    if Counter(word) != {i: 2 for i in range(1, size + 1)}:
        raise ValueError("each weight needs a label occurring exactly twice")
    rows = [0] * size
    active = 0
    for label in word:
        i = label - 1
        active ^= 1 << i
        rows[i] ^= active & ~(1 << i)
    return rows


def kernel_size(rows, mask):
    pivots = {}
    for i, row in enumerate(rows):
        if not (mask >> i & 1):
            continue
        v = row & mask
        while v:
            lead = v.bit_length()
            if lead not in pivots:
                pivots[lead] = v
                break
            v ^= pivots[lead]
    return 1 << (mask.bit_count() - len(pivots))


def polynomial(word, weights):
    rows = adjacency(word, len(weights))
    size = 1 << len(rows)
    coeff = [kernel_size(rows, mask) for mask in range(size)]
    # Walsh transform of the binary kernel sizes, then combine equal powers.
    for i in range(len(rows)):
        bit = 1 << i
        for mask in range(size):
            if mask & bit:
                a, b = coeff[mask ^ bit], coeff[mask]
                coeff[mask ^ bit], coeff[mask] = a + b, a - b
    total = sum(weights)
    out = Counter()
    for mask, value in enumerate(coeff):
        k = total + 2 * sum(w for i, w in enumerate(weights) if mask >> i & 1)
        out[k] += value
    return {k: Fraction(c, size) for k, c in sorted(out.items()) if c}


def order(poly):
    # The powers of the distinct nonzero exponents form a Vandermonde matrix.
    for h in range(1, len(poly) + 1):
        value = sum(c * k ** h for k, c in poly.items())
        if value:
            return h, value
    assert poly == {0: 1}
    return None


def self_test():
    assert polynomial([], []) == {0: 1}
    assert polynomial([1, 2, 1, 2], [1, -1]) == {0: 1}
    assert polynomial([1, 2, 3, 1, 2, 3], [1, 2, -3]) == {0: 1}
    assert order(polynomial([1, 2, 2, 1], [1, -1])) == (2, -6)
    path = [1, 2, 1, 3, 2, 4, 3, 4]
    assert order(polynomial(path, [1, 1, -4, 2])) == (4, 1152)
    assert order(polynomial([1, 2, 3, 4, 4, 1, 3, 2], [-1, 1, 1, 1]))[0] == 3

    # Compare against exact TL closure moments, including endpoint order.
    tl = runpy.run_path(str(Path(__file__).with_name("jones-power-test.py")))

    def jones_moment(n, word, h):
        # Evaluate [2]V = q^w sum [N+1-2j] trace_j in q=e^(x/2).
        w = sum(1 if i > 0 else -1 for i in word)
        rhs = Counter({w + k: 1 for k in range(-n, n + 1, 2)})
        for j in range(1, n // 2 + 1):
            trace = dict(tl["traces"](n, j, word, [1]))[1]
            for k in range(2*j - n, n - 2*j + 1, 2):
                tl["add_shift"](rhs, trace, w + k)
        moments = []
        for r in range(h + 1):
            v = Fraction(sum(c * k ** r for k, c in rhs.items()), 2 ** (r + 1))
            for i in range(r - 2, -1, -2):
                v -= moments[i] * Fraction(comb(r, i), 2 ** (r - i))
            moments.append(v)
        return moments[h]

    # Fixed pure pieces, given by their pairs and signed linkings. Each is
    # a conjugate of a power of a generator square.
    for n, pairs, h in (
        (3, [(1, 2, 1), (2, 3, -1)], 2),
        (3, [(2, 3, -1), (1, 2, 1)], 2),
        (4, [(1, 3, 1), (2, 4, 2), (2, 3, -1)], 3),
        (4, [(3, 4, 2), (2, 4, -4), (1, 3, 1), (1, 2, 1)], 4),
        (5, [(2, 5, -1), (1, 2, 1), (2, 5, 1)], 4),
    ):
        endpoints = [i + 1 for x in range(1, n + 1)
                     for i in reversed(range(len(pairs))) if x in pairs[i][:2]]
        poly = polynomial(endpoints, [w for a, b, w in pairs])
        difference = 0
        for z in range(h + 1):
            word = ()
            for a, b, w in pairs:
                prefix = tuple(range(b - 1, a, -1))
                word += prefix + (a if w > 0 else -a,) * (2 * abs(w) * z) + tl["inverse"](prefix)
            closure = word + tl["rotation"](n)
            difference += (-1)**(h-z) * comb(h, z) * jones_moment(n, closure, h)
        factorial = 1
        for i in range(2, h + 1):
            factorial *= i
        assert difference == factorial * sum(c * k ** h for k, c in poly.items())
    print("Chord, Fourier and exact Jones derivative checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", type=int, nargs="*")
    parser.add_argument("--weights", type=int, nargs="+")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if not args.weights:
        parser.error("supply the signed linking numbers with --weights")
    try:
        poly = polynomial(args.word, args.weights)
    except ValueError as exc:
        parser.error(str(exc))
    print("Phi =", " + ".join(f"({v})Y^{k}" for k, v in poly.items()))
    result = order(poly)
    if result:
        h, derivative = result
        print(f"Derivative of order {h} is {derivative}. At most {h} unit-Jones exponents.")
    else:
        print("All leading derivatives vanish. Jones one remains undecided.")


if __name__ == "__main__":
    main()
