#!/usr/bin/env python3
"""Test sparse negatives via cycle traces and the order-five obstructions.

Use a knot braid or --gauss and crossing names with writhe signs on both visits.
The order and coefficient are for V(exp(h))-1 on each connected summand.
For the graph tests see notes/jones-clique-separators.md
and notes/jones-wheel-blocks.md.
With dependent triangles the degree test in notes/jones-pair-degree.md
can return a degree or lower bound without computing the Taylor order.
On trees of cliques, positive_real_zero lists the zero-based pair indices
forcing a real root above one. See notes/jones-clique-bouquets.md.
With nested supports, lowest_degree and lowest_coefficient give the
bottom term as in notes/jones-nested-cliques.md.
On larger blocks a determinant divisor can certify a difference at order at least six.
"""
from fractions import Fraction
from math import factorial
from pathlib import Path
from runpy import run_path

tree = run_path(str(Path(__file__).with_name("jones-triangle-tree.py")))
many = tree["many"]
triangle = many["triangle"]
sparse = triangle["sparse"]
flow, two = sparse["flow"], sparse["two"]


def restrict(word, signs, keep):
    names = sorted(keep)
    index = {x: i for i, x in enumerate(names)}
    return [index[x] for x in word if x in index], [signs[x] for x in names]


def cycle_lengths(info):
    adjacent = [dict() for _ in info["pairs"]]
    for (i, j), a in zip(info["edges"], info["edge_lengths"]):
        adjacent[i][j] = adjacent[j][i] = a
    leaves = [i for i, ns in enumerate(adjacent) if len(ns) == 1]
    while leaves:
        i = leaves.pop()
        if adjacent[i]:
            j, _ = adjacent[i].popitem()
            del adjacent[j][i]
            if len(adjacent[j]) == 1:
                leaves.append(j)
    assert all(len(ns) in (0, 2) for ns in adjacent)
    return [a for i, ns in enumerate(adjacent) for j, a in ns.items() if i < j]


def summand(word, signs):
    info = sparse["analyze"](word, signs)
    if info["v2"]:
        return dict(info, order=2, coefficient=-3*info["v2"])
    if info["v3"]:
        return dict(info, order=3, coefficient=-3*info["v3"]//2)
    if info["triangles"] == 1:
        return triangle["detect"](word, signs, info)
    if info["triangles"]:
        return tree["detect"](word, signs, info)
    if not info["edges"]:
        return info
    cycle = cycle_lengths(info)
    r = len(cycle)
    assert cycle.count(0) % 2 == 0 and (not r or r >= 4)
    assert all(a == 0 or a % 2 for a in info["edge_lengths"])
    fourth = sum(3*(a*a-1)//4 for a in info["edge_lengths"] if a) + 18*(r == 4)
    info.update(cycle_length=r, fourth=fourth)
    if fourth:
        return dict(info, result="Jones differs from one", order=4, coefficient=fourth)
    if r:
        return dict(info, result="Jones differs from one", order=r,
                    coefficient=2**r+2*(-1)**r)
    return dict(info, result="unknot by tree reduction")


def analyze(word, signs):
    ns, _, _ = two["directed"](word, signs)
    if any(s < 0 and (len(ns[i]) != 2 or any(signs[j] < 0 for j in ns[i]))
           for i, s in enumerate(signs)):
        raise ValueError("each negative crossing must meet exactly two positives and no negatives")
    original = len(signs)
    original_word, original_signs, original_ns = word, signs, ns
    while True:
        rows = flow["interlacement"](word)
        keep = set(range(len(signs)))
        unmatched = {}
        for i, (row, sign) in enumerate(zip(rows, signs)):
            if not row:
                keep.remove(i)
            elif unmatched.get((row, -sign)):
                keep.remove(i)
                keep.remove(unmatched[row, -sign].pop())
            else:
                unmatched.setdefault((row, sign), []).append(i)
        if len(keep) == len(signs):
            break
        word, signs = restrict(word, signs, keep)
    ns, _, _ = two["directed"](word, signs)
    pieces = [summand(*restrict(word, signs, block))
              for block in sparse["components"](range(len(signs)), ns)]
    results = {p["result"] for p in pieces}
    result = "unknot"
    if "Jones differs from one" in results:
        result = "Jones differs from one"
    elif "inconclusive" in results:
        result = "inconclusive"
        # Erasing a last negative can leave two new outside vertices.
        # Keep the original pairs with signed lengths for an additional test.
        if original != len(signs):
            for block in sparse["components"](range(original), original_ns):
                w, s = restrict(original_word, original_signs, block)
                info = sparse["analyze"](w, s)
                if info["triangles"] and not (info["v2"] or info["v3"]):
                    proof = tree["detect"](w, s, info)
                    if proof["result"] == "Jones differs from one":
                        return dict(result=proof["result"], erased=original-len(signs),
                                    summands=pieces, before_erasure=proof)
    return dict(result=result, erased=original-len(signs), summands=pieces)


def cycle_word(n, length=None):
    if n < 4:
        raise ValueError("cycle length must be at least four")
    if length is None:
        length = n % 2
    if length and (n % 2 == 0 or length % 2 == 0):
        raise ValueError("a single decorated edge requires an odd cycle and odd length")
    base = [0, n-1]+[x for i in range(1, n) for x in (i, i-1)]
    extra = list(range(n, n+length))
    base = extra+base[:2]+extra[::-1]+base[2:]
    return sparse["expand"](base, [0]*n, [2+length]+[2]*(n-2)+[2+length])


def cycle_value(n, z, X):
    q = 2-X-1/X
    C = (1-X*X)/q
    L = (C+X*X)*(1-X**-2)
    return 1+L**n+(q-2)*(q*C*C*X**-4)**(z//2)*(C*X**-4*(1-X))**(n-z)


def self_test():
    def compare(word, signs):
        data = analyze(word, signs)
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        assert (poly == {0: 1}) == (data["result"] == "unknot")
        if poly != {0: 1}:
            part, = data["summands"]
            k = part["order"]
            for j in range(1, k):
                assert sum(i**j*c for i, c in poly.items()) == 0
            assert sum(i**k*c for i, c in poly.items()) == factorial(k)*part["coefficient"]
        return data, poly

    for a in [0, 1, 3, 5]:
        extra = list(range(2, 2+a))
        base = [0, 1]+extra+[0, 1]+extra[::-1]
        data, _ = compare(*sparse["expand"](base, [0, int(not a)], [a+2, max(a, 1)]))
        assert (data["result"] == "unknot") == (a <= 1)
    for n in [4, 5]:
        _, poly = compare(*cycle_word(n))
        for X in map(Fraction, [-3, -2, 2, 3]):
            assert cycle_value(n, n-n%2, X) == sum(c*(-X)**i for i, c in poly.items())
    data, _ = compare(*cycle_word(5, 3))
    assert data["summands"][0]["fourth"] == 6
    # A branch on a four-cycle. Its end has chi=1, b=1.
    base = [4, 0, 4, 3, 1, 0, 2, 1, 3, 2]
    data, _ = compare(*sparse["expand"](base, [0]*4+[1], [4, 2, 2, 2, 1]))
    assert data["summands"][0]["fourth"] == 18
    data, _ = compare([0, 1, 2, 3, 1, 0, 3, 2], [-1, 1, 1, 1])
    assert data["erased"] == 4
    # Check the general rule directly, without evaluating an exponential sum.
    data = analyze(*cycle_word(19))
    assert data["summands"][0]["coefficient"] == 2**19-2
    data = analyze(*triangle["example"]())
    assert data["summands"][0]["coefficient"] == -96
    data = analyze(*many["example"](2))
    part, = data["summands"]
    assert (part["triangles"], part["order"], part["coefficient"]) == (4, 5, -240)
    data = analyze(*tree["example"]())
    part, = data["summands"]
    assert (part["triangles"], part["fourth"], part["fifth"]) == (2, 12, -36)
    print("Verified trees, cycle traces, erasures and examples with one, two and four triangles.")


if __name__ == "__main__":
    two["one"]["command_line"](analyze, self_test, __doc__)
