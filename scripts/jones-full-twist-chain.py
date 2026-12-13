#!/usr/bin/env python3
"""Predict low bracket coefficients for a six-end chain, without twisting.

Alternate [k, positive boundary word] and nonzero signed side exponents.
For example [[1,[1]],2,[1,[2]]] applies a top full twist, 1, two 3's,
a top full twist and 2, starting and closing with three straight strands.
See notes/jones-full-twist-chain.md for the proof.
"""

import argparse
import json
from pathlib import Path
import runpy

three = runpy.run_path(str(Path(__file__).with_name("jones-periodic-three.py")))
full = (1, 2)*3


def side(s):
    if s == 1:
        return 6, -1
    if s > 1:
        return 2, 1
    return 2*s, (-1)**(s % 2)


def predict(chain):
    if not isinstance(chain, list) or len(chain) % 2 != 1:
        raise ValueError("use a nonempty odd-length alternating list")
    powers = chain[1::2]
    if any(type(s) is not int or not s for s in powers):
        raise ValueError("each side exponent must be a nonzero integer")
    n = len(powers)
    degree, lead = -2, 1
    short = []
    clear = []
    for j, entry in enumerate(chain[::2]):
        if not (isinstance(entry, list) and len(entry) == 2 and type(entry[0]) is int
                and isinstance(entry[1], list)
                and all(type(i) is int and i in (1, 2, 4, 5) for i in entry[1])):
            raise ValueError("use [k, list of indices from 1,2,4,5] between side powers")
        k, word = entry
        lower = 1+sum(s == 1 for s in powers[max(0, j-1):j+1])
        if k < lower:
            raise ValueError(f"full twist count at position {j+1} must be at least {lower}")
        clear.append(k == 1 and not {2, 4}.intersection(word))
        short.extend(word)
        if j < n:
            value, sign = side(powers[j])
            degree += value
            lead *= sign
            if powers[j] % 2:
                short.append(3)
    # Full twists are pure and only the parity of the side powers matters.
    knot = three["oriented"](4, short) is not None
    coeff = {degree: lead, degree+2: -lead*sum(s != 2 for s in powers)}
    if not n:
        coeff[degree+4] = lead
    elif all(s == 2 for s in powers):
        a = sum(clear[1:-1])
        ends = clear[0]+clear[-1]
        coeff[degree+4] = lead*(1-n+a)
        if a == n-1:
            coeff[degree+6] = lead*(2-ends)
    if knot:
        assert sum(c != 0 for c in coeff.values()) >= 2
    return {"knot": knot, "raw coefficients in q": coeff}


def direct(chain):
    word = []
    for i, block in enumerate(chain):
        if i % 2:
            word.extend(([3] if block > 0 else [-3])*abs(block))
        else:
            k, w = block
            word.extend(full*k)
            word.extend(w)
    x, y, z, h, a = three["vector"](4, word)
    delta, add, times = three["delta"], three["add"], three["times"]
    poly = add(times(times(delta, delta), a), times(delta, add(x, h)), y, z)
    return three["oriented"](4, word) is not None, poly


def self_test():
    for chain in (
        [[1, [1, 2]]],
        [[1, []], 2, [1, []]],
        [[1, [1]], 2, [1, [2]]],
        [[1, [1, 5]], 2, [1, []], 2, [1, [1]], 2, [1, [4]]],
        [[2, [1, 5]], 2, [1, [2]], 2, [2, [4]], 2, [1, []]],
        [[1, [1]], 2, [1, [2, 2]], 2, [1, [2]]],
        [[1, []], -1, [1, [1, 2, 4]], -3, [1, [4]]],
        [[1, [1]], 3, [1, [2, 4]], 2, [1, []], -2, [1, [5, 1]]],
        [[2, [1]], 1, [3, [5]], 1, [2, [2]], -5, [1, []]]
    ):
        result = predict(chain)
        knot, poly = direct(chain)
        assert knot == result["knot"]
        coeff = result["raw coefficients in q"]
        assert min(poly) == min(coeff)
        assert all(poly.get(i, 0) == coeff.get(i, 0) for i in range(min(coeff), max(coeff)+1))
    print("Side powers, full twists, closure pairings and low bracket coefficients passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("chain", type=json.loads, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    try:
        print(json.dumps(predict(args.chain), indent=2))
    except ValueError as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
