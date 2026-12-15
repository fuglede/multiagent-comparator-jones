#!/usr/bin/env python3
"""The determinant-one family with a long initial gap in the Jones polynomial.

See notes/jones-theta-gap.md. --gauss prints a signed Gauss word, with
both visits carrying the writhe sign. No full state sum is used.
"""
import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from runpy import run_path

blocks = run_path(str(Path(__file__).with_name("jones-negative-blocks.py")))
flow, lift, div = blocks["flow"], blocks["lift"], blocks["base"]
arms = (5, 5, 2, 2)
g = sum(arms)


def follow(rotation):
    incidence, successor = defaultdict(list), {}
    for i, cycle in enumerate(rotation):
        for j, edge in enumerate(cycle):
            incidence[edge].append(i)
            successor[i, edge] = cycle[(j+1) % len(cycle)]
    assert all(len(ends) == 2 for ends in incidence.values())
    start = state = (0, rotation[0][0])
    word = []
    while True:
        i, edge = state
        word.append(edge)
        k = sum(incidence[edge])-i
        state = (k, successor[k, edge])
        if state == start:
            break
    assert len(word) == 2*len(incidence)
    return word


def junction(length):
    if length < 4 or length % 2:
        raise ValueError("use an even path length at least four")
    rotation, signs, roots = [], [], []

    def block():
        left, right = [], []
        for n, s in ((2, -1), (2, 1), (length, 1)):
            a = len(signs)
            left.append(a)
            right.append(a+n-1)
            signs.extend([s]*n)
            rotation.extend([[j, j+1] for j in range(a, a+n-1)])
        return left, right

    for arm, n in enumerate(arms):
        left, right = block()
        roots.append(left)
        for _ in range(n-1):
            new, other = block()
            cyc = [right[1], new[2], right[0], new[0], right[2], new[1]]
            rotation.append(cyc[::-1] if arm == 0 else cyc)
            right = other
        cyc = [right[1], right[0], right[2]]
        rotation.append(cyc[::-1] if arm == 0 else cyc)
    (n, p, a), (m, q, b), (r, s, c), (u, v, d) = roots
    rotation.insert(0, [p, b, n, m, r, a, s, u, c, v, q, d])
    return follow(rotation), signs


def binary_forms(word, length):
    """Recover the form in coordinates reading the P and L paths."""
    rows = flow["interlacement"](word)
    basis = [(4+length)*i+j for i in range(g) for j in (2, 4)]
    gram = [flow["restrict"](rows[j], basis) for j in basis]
    omega = lift["binary_inverse"](gram)
    for i in range(g):
        for j, want in enumerate((3, 1, 2)):
            k = (4+length)*i+2*j
            bit = flow["apply"](omega, flow["restrict"](rows[k], basis))
            assert bit == want << (2*i)
    assert not any(flow["restrict"](x, list(range(0, 2*g, 2))) for x in omega[::2])
    odd = list(range(1, 2*g, 2))
    b = [flow["restrict"](row, odd) for row in omega[::2]]
    y = [flow["restrict"](row, odd) for row in omega[1::2]]
    return omega, b, y


def survivors(b):
    """For sizes 1, 2, 3, keep sets with no coloop outside the chosen rows."""
    out = []
    for size in (1, 2, 3):
        for subset in combinations(range(g), size):
            mask = sum(1 << i for i in subset)
            columns = [sum(((row >> j) & 1) << i for i, row in enumerate(b)) & ~mask
                       for j in subset]
            r = div["rank"](columns)
            if all(div["rank"](columns[:j]+columns[j+1:]) == r for j in range(size)):
                out.append(subset)
    return out


def evaluate_triple(omega, triple):
    """Exact Laurent coefficient of the surviving three long variables.

    V is expanded in the weights of the long paths, with X=-t.
    The returned numerator uses common denominator D^g.
    """
    one = {0: 1}
    add, mul, shift = flow["add"], flow["mul"], flow["shift"]
    powers = [one]
    for _ in range(g):
        powers.append(mul(powers[-1], flow["loop_squared"]))
    coeff = {}
    # In a chosen block the label masks on (x,y) are 3,1,2.
    for state in range(1 << (3*len(triple))):
        weight = one
        excluded = [2 << (2*i) for i in range(g) if i not in triple]
        for j, i in enumerate(triple):
            for k, (bits, m) in enumerate(((3, -2), (1, 2), (2, None))):
                present = state >> (3*j+k) & 1
                if not present:
                    excluded.append(bits << (2*i))
                if m is None:
                    if not present:
                        weight = shift(weight, 0, -1)
                elif present:
                    weight = shift(weight, m, 1)
                else:
                    weight = add(weight, shift(weight, m, -1))
        exponent = flow["exponent"](omega, excluded)
        coeff = add(coeff, mul(weight, powers[exponent]))
    return coeff


def self_test():
    for length in (4, 6, 12):
        word, signs = junction(length)
        info = blocks["analyze"](word, signs)
        assert info["genus"] == 14 and info["order"] == 0 and info["leading"] == 1
        assert info["reason"] == "remaining theta case"
        assert lift["determinant"](lift["matrix"](*lift["lift"](word, signs))) == 1
        part, = div["analyze"](word, signs)["components"]
        assert part["first_nonzero_trace"] == [1, 32]
        omega, b, y = binary_forms(word, length)
        # Compare with the incidence pattern in the proof.
        edges = [(i, i+1) for i in range(13) if i not in (4, 9, 11)]
        edges.append((0, 5))
        expected_b = [0]*g
        for i, j in edges:
            expected_b[i] |= 1 << j
            expected_b[j] |= 1 << i
        expected_y = expected_b[:]
        for i, j in [(5, 12), (12, 10), (10, 0)]:
            expected_b[i] |= 1 << j
            if i != 5:
                expected_y[i] |= 1 << j
                expected_y[j] |= 1 << i
        assert b == expected_b and y == expected_y
    assert survivors(b) == [(10, 11, 13)]
    coeff = evaluate_triple(omega, (10, 11, 13))
    # D^14 has lowest exponent -14 and leading coefficient one.
    assert min(coeff) == -18 and coeff[-18] == -1
    print("Verified the genus-14 junction, determinant one, trace 32 and the unique leading triple.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--gauss", type=int, metavar="L", help="even common length at least four")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.gauss is not None:
        word, signs = junction(args.gauss)
        print(*((i+1)*signs[i] for i in word))
    else:
        parser.print_help()


if __name__ == "__main__":
    main()
