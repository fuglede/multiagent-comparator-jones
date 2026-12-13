#!/usr/bin/env python3
"""Check the ribbon recurrence, isolation identity and Alexander-one family.

A band list reads from the root to the leaf and contains pairs (pierced disk,
signed intersection multiplicity). Leaves are numbered from 1, root 0.
The determinant comparisons at positive integers certify polynomial identities
by degree. See notes/jones-ribbon-cycles.md.
"""

import argparse
from pathlib import Path
import runpy


def sibling(file):
    return runpy.run_path(str(Path(__file__).with_name(file)))


det = sibling("jones-annular-determinant.py")["determinant"]
weight = sibling("jones-annular-cycles.py")["weight"]


def scaled_root(bands, t):
    """det(I-E(t)) multiplied by t to the total positive multiplicity."""
    n = len(bands)
    matrix = []
    for j, band in enumerate(bands):
        scale = 1
        p = [0]*n
        for a, m in band:
            if not (0 <= a <= n) or not m:
                raise ValueError(f"invalid piercing {(a, m)}")
            denom, num = t**max(m, 0), t**max(-m, 0)
            p = [x*num for x in p]
            if a:
                p[a-1] += (denom-num)*scale
            scale *= denom
        p[j] -= scale
        matrix.append([-x for x in p])
    return det(matrix)


def seifert_root(bands, t):
    """Independent specialization of Friedl-Misev-Zupan, Proposition 4.3."""
    marks = [(j, a, 1 if k > 0 else -1)
             for j, band in enumerate(bands, 1) for a, k in band
             for _ in range(abs(k))]
    matrix = []
    for i, (j, a, mu) in enumerate(marks):
        # The local arrow points toward the component containing the target.
        d = 1 if j == a else -1
        row = []
        for l, (k, b, nu) in enumerate(marks):
            if l == i:
                row.append(1 if mu*d == 1 else t)
                continue
            if a == j:
                path = -int(k == j and l > i)
            elif k == a:
                path = -1
            else:
                path = int(k == j and l < i)
            local = 1 if k == b else -1
            label_sign = nu*local
            row.append((t-1)*path*local*label_sign)
        matrix.append(row)
    return det(matrix)


def compare(bands, trivial=False):
    """After scaling both determinants have degree at most the mark count."""
    degree = sum(abs(k) for band in bands for _, k in band)
    shift = sum(max(k, 0) for band in bands for _, k in band)
    for t in [-1, *range(1, degree+2)]:
        a, b = scaled_root(bands, t), seifert_root(bands, t)
        assert a == b, (bands, t, a, b)
        if trivial:
            assert a == t**shift


def split_cycle(s, n):
    """Two s-cycles, with a and b labeled 2 and s+1."""
    assert s >= 3 and n > 0
    return [[(2, n), (s+1, -n)], [(3, n)],
            *[[(j+1, n)] for j in range(3, s)], [(1, n)], [(3, n)]]


def commutator(letters):
    terms = [([letters[0]], 1)]
    for v in letters[1:]:
        terms = [new for w, c in terms for new in [(w+[v], c), ([v]+w, -c)]]
    return terms


def self_test():
    compare([[(1, -1), (0, 1)]])
    compare([[(2, 1), (1, -1), (0, 2), (3, -1)], [(1, -2), (3, 1)],
             [(3, 1), (2, -1), (1, 1), (3, -1)]])
    compare([[], [(0, 2), (1, -2)], [], [(1, -1), (2, -1), (4, 2)]])
    for s in range(3, 8):
        compare(split_cycle(s, 2), trivial=True)
        a = weight(list(range(s)))
        b = weight([0, 2, 1]+list(range(3, s)))
        assert a-b == -2*(2+(-2)**(s-1))
        if s >= 4:
            total = sum(c*d*weight(list(reversed(x+y)))
                        for x, c in commutator([0, 1])
                        for y, d in commutator(list(range(2, s))))
            assert total == 6*2**(s-2)
    print("Ribbon cycle checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--example", type=int, nargs=2, metavar=("S", "N"))
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.example:
        s, n = args.example
        bands = split_cycle(s, n)
        print("Signed lists:", bands)
        print("Knot order:", [1, 2, 3, s+1, *range(4, s+1)])
        print("Absolute Jones coefficient:", 2*abs(2+(-2)**(s-1))*n**s)
    else:
        parser.print_help()
