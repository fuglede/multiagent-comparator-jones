#!/usr/bin/env python3
"""Check the signed flat tests on a classical knot diagram.

Use a braid width and letters or a signed Gauss word (--gauss). Optional
--lengths gives odd signed twist lengths in crossing order. The Gauss
word is assumed realizable. See notes/jones-signed-flats.md.
"""
from pathlib import Path
from runpy import run_path

divisor = run_path(str(Path(__file__).with_name("jones-common-divisor.py")))
flow, rank = divisor["flow"], divisor["rank"]


def negative_end(omega, totals):
    """Apply (4), returning two Laurent coefficients, or None off its domain."""
    n = len(omega)
    pos = [x for x in totals if totals[x] > 0]
    neg = [x for x in totals if totals[x] < 0]
    if any(totals[x] < 2 for x in pos):
        return None

    def isotropic(basis):
        return not any(flow["apply"](basis, flow["apply"](omega, v)) for v in basis)

    w = flow["kernel"](pos, n)
    restrictions = {flow["apply"](w, x) for x in neg}
    if 0 in restrictions or not isotropic(w):
        return None
    h, s, c = len(w), len(restrictions), 0
    for x in pos:
        if totals[x] == 2:
            larger = flow["kernel"]([y for y in pos if y != x], n)
            if len(larger) == h+1 and isotropic(larger):
                c += 1
    m = sum(totals[x] for x in neg)
    sign = -1 if m % 2 else 1
    return dict(order=m+n//2-h, leading=sign, next=sign*(c-n+2*h-s))


def disjoint_circuits(columns):
    """Check disjoint supports of the fundamental circuit basis."""
    width = max(columns, default=0).bit_length()
    transposed = [flow["apply"](columns, 1 << i) for i in range(width)]
    used = 0
    for row in flow["kernel"](transposed, len(columns)):
        if used & row:
            return False
        used |= row
    return True


def one_side(left, right, labels, weights):
    if min(weights[i] for i in left)*max(weights[i] for i in left) <= 0:
        return []
    if any(abs(weights[i]) == 1 and weights[i]*weights[left[0]] > 0 for i in right):
        return []
    positives = [labels[i] for i in right if weights[i]*weights[left[0]] > 0]
    negatives = [labels[i] for i in right if weights[i]*weights[left[0]] < 0]
    r = rank(positives)
    tests = []
    if all(rank(positives+[x]) > r for x in negatives):
        tests.append("positive flat")
    if disjoint_circuits([labels[i] for i in right]):
        tests.append("disjoint circuits")
    return tests


def analyze(word, lengths):
    omega, totals = divisor["reduced_data"](word, lengths)
    if not omega:
        return dict(result="unknot by erasure")
    low = negative_end(omega, totals)
    high = negative_end(omega, {x: -a for x, a in totals.items()})
    one = dict(order=0, leading=1, next=0)
    detected = any(data and data != one for data in (low, high))
    tests = []
    labels, weights = list(totals), list(totals.values())
    if rank(omega) == len(omega):
        graph = divisor["pairing_graph"](omega, totals)
        for i, (l, r) in enumerate(divisor["components"](graph), 1):
            for left, right in ((l, r), (r, l)):
                checks = one_side(left, right, labels, weights)
                if checks:
                    tests.append(dict(component=i, single_sign_side=left, tests=checks))
                    detected = True
    return dict(result="Jones differs from one" if detected else "inconclusive",
                low=low, mirror_low=high, component_tests=tests)


def small_flat_counts(columns, weights):
    """Small self-test only. Return (minimum, multiplicity, next count)."""
    costs = []
    for mask in range(1 << len(columns)):
        inside = [x for i, x in enumerate(columns) if mask >> i & 1]
        r = rank(inside)
        outside = [i for i in range(len(columns)) if not mask >> i & 1]
        if all(rank(inside+[columns[i]]) > r for i in outside):
            costs.append(r+sum(weights[i] for i in outside))
    m = min(costs)
    return m, costs.count(m), costs.count(m+1)


def self_test():
    def compare(word, lengths):
        poly = flow["evaluate"](*flow["binary_data"](word, lengths))
        info = analyze(word, lengths)
        assert info["result"] == "Jones differs from one" and poly != {0: 1}
        for data, direction in [(info["low"], 1), (info["mirror_low"], -1)]:
            if data:
                m = min(direction*i for i in poly)
                assert data == dict(order=m, leading=poly[direction*m],
                                    next=poly.get(direction*(m+1), 0))
        return info, poly

    # An arbitrary-sign circuit on three columns, with the other side positive.
    path = [0, 1, 2, 3, 1, 0, 4, 5, 3, 2, 6, 7, 5, 4, 8, 9, 7, 6, 9, 8]
    for weights in [(2, 2, 2), (-2, -2, 4), (2, -4, 2), (2, 4, -2),
                    (4, 4, -2), (4, -6, 2), (-2, -2, -2)]:
        a, b, c = weights
        lengths = [x for m in (a, 2, b, 2, c) for x in (1, m-1)]
        info, poly = compare(path, lengths)
        assert any("disjoint circuits" in row["tests"] for row in info["component_tests"])
        e, count, _ = small_flat_counts([1, 3, 2], weights)
        assert (min(poly), poly[min(poly)]) == (e, count)

    # In a three-strand repetition the two bundles give complementary colors.
    for k in (4, 5):
        word = flow["gauss_word"](3, [1, 2]*k)
        info, poly = compare(word, [-1, 3]*k)
        assert info["low"] and info["low"]["leading"] == (-1)**k
        assert info["component_tests"]
        # Unit positive lengths on the entire left side. Right side
        # has one negative, hence the positive set is not a flat.
        right = [-1]+[3]*(k-1)
        info, poly = compare(word, [x for m in right for x in (1, m)])
        assert info["component_tests"][0]["tests"] == ["disjoint circuits"]
        # The full flat wins. All k unit labels form one equivalence
        # class, and each of k-1 pairs on the right costs one extra.
        assert min(poly) == k-1 and poly[k-1] == 1 and poly.get(k, 0) == 0
        info, poly = compare(word, [1, -3]+[1, 3]*(k-1))
        assert min(poly) == k-2 and poly[k-2] == k-1

    # A six-vertex path. The order and leading coefficient both agree
    # with the unknot, so the second coefficient is essential in (4).
    word = path[:-2]+[10, 11, 9, 8, 11, 10]
    info, _ = compare(word, [-1, -1]+[1]*10)
    assert info["low"]["order"] == 0 and info["low"]["leading"] == 1
    assert info["low"]["next"] < 0

    assert disjoint_circuits([1, 2, 3, 4, 8, 12])
    # K_{2,3} with the extra pole edge. Use vertex w as the ground.
    columns = [1, 3, 2, 5, 4, 9, 8]
    assert not disjoint_circuits(columns)
    assert small_flat_counts(columns, [-4]+[2]*6) == (4, 1, 8)
    print("Verified two Laurent coefficients, flat minima, circuit tests and the overlapping example.")


if __name__ == "__main__":
    divisor["command_line"](analyze, self_test, __doc__)
