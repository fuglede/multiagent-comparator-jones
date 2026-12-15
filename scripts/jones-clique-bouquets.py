#!/usr/bin/env python3
"""Positive real zeros and Jones detection in notes/jones-clique-bouquets.md."""
from itertools import combinations
from math import factorial
from pathlib import Path
from runpy import run_path


def blocks(n, edges, components):
    """Recognize a connected tree of cliques of size at most four."""
    ns = [set() for _ in range(n)]
    for i, j in edges:
        ns[i].add(j)
        ns[j].add(i)
    if n < 2 or len(next(components(range(n), ns))) != n:
        return None
    parts = set()
    for i, j in edges:
        group = (ns[i] & ns[j]) | {i, j}
        if len(group) > 4 or any(not group-{k} <= ns[k] for k in group):
            return None
        parts.add(tuple(sorted(group)))
    # The incidence graph is connected, and is a tree precisely at equality.
    if sum(len(g)-1 for g in parts) != n-1:
        return None
    return ns, sorted(parts)


def loss(private, y, neighbors):
    """Order of the private polynomial at u=1/t=0 after the real zero tests."""
    values = sorted(private, key=y.__getitem__)
    i = values[0]
    if y[i] > 0:
        return 0
    if len(values) == 1 or y[values[1]] > 1:
        return 2
    j = values[1]
    if len(neighbors[i] & neighbors[j]) > 1:
        return 3
    return 5 if len(values) == 3 and y[values[2]] == 2 else 4


def detect(info, neighbors, components):
    """The caller checks independence of the outside positive crossings."""
    if info["outside_nonedges"]:
        return {}
    data = blocks(len(neighbors), info["edges"], components)
    if data is None:
        return {}
    ns, parts = data
    x = [-d//2 for d in info["D"]]
    y = [len(row)-a for row, a in zip(ns, x)]
    witness = None
    for i, v in enumerate(y):
        if v < 0:
            witness = [i]
            break
        if v == 0:
            tied = sorted(j for j in ns[i] if y[j] == 0)
            ones = sorted(j for j in ns[i] if y[j] == 1)
            if tied or len(ones) >= 2:
                witness = [i]+(tied[:1] or ones[:2])
                break
    if witness:
        return dict(result="Jones differs from one", positive_real_zero=witness)
    common = set(parts[0]).intersection(*parts[1:])
    if not common or not any(len(g) == 4 for g in parts):
        return {}
    center = min(common)
    private = [sorted(set(g)-{center}) for g in parts]
    orders = [loss(p, y, neighbors) for p in private]
    proof = dict(center=center, private=private, degree_losses=orders,
                 center_exponent=2*y[center])
    result = dict(result="Jones differs from one", clique_bouquet=proof)
    total, active = sum(orders), 2*y[center]
    degree = 2*len(ns)-min(total, active)
    if total > active:
        return dict(result, degree=degree, leading_coefficient=-1)
    if total < active:
        lead = 1
        for p, k in zip(private, orders):
            if k == 5:
                i, _, j = sorted(p, key=y.__getitem__)
                if len(neighbors[i] & neighbors[j]) > 1:
                    lead *= 2
        return dict(result, degree=degree, leading_coefficient=lead)
    # Equal exponents force a single K4 and only short private ties
    # inside triangles. Formula (10) resolves the next coefficient.
    assert sum(len(p) == 3 for p in private) == 1
    assert all(k in (0, 2, 4) for k in orders)
    short = sum(y[j] == 0 and len(neighbors[j] & neighbors[center]) <= 1
                for p in private for j in p)
    lead = total//2-short
    assert lead >= 0
    if lead:
        return dict(result, degree=degree-1, leading_coefficient=lead)
    return result


def example(sparse, center, petals, extra_leaf=False):
    """A full support on each petal and optional nested chords on its first edge."""
    x = [center]+[a for row, _ in petals for a in row]
    if extra_leaf:
        x.append(1)
    n = len(x)
    next_pair, label = 1, n
    base = [0, 0]
    for row, count in petals:
        private = list(range(next_pair, next_pair+len(row)))
        next_pair += len(row)
        assert count % 2 == 0 and (count == 0 or len(row) >= 2)
        extra = list(range(label+1, label+1+count))
        head = extra+private[:2]+extra[::-1]+private[2:]+[label]
        index = base.index(0)
        base[index:index+1] = head+[0]+private+[label]
        label += 1+count
    if extra_leaf:
        index = base.index(2)
        base[index:index+1] = [n-1, label, 2, n-1, label]
    rows = sparse["flow"]["interlacement"](base)
    lengths = [2*((rows[i] % (1 << n)).bit_count()-a)+(rows[i] >> n).bit_count()
               for i, a in enumerate(x)]
    assert min(lengths) >= 1
    return sparse["expand"](base, [0]*n, lengths)


def check_diagrams(cycles):
    """Recover both branch functions from two full Jones polynomials per petal."""
    flow, sparse = cycles["flow"], cycles["sparse"]
    add, shift, mul = [flow[key] for key in ("add", "shift", "mul")]
    cache = {}

    def divide(p, divisor):
        # Exact Laurent division by a fixed monic polynomial.
        out = {}
        lo, hi = min(p)-min(divisor), max(divisor)
        while p:
            k = max(p)-hi
            assert k >= lo
            out[k] = p[k+hi]
            p = add(p, shift(divisor, k, -out[k]))
        return out

    def functions(row, count):
        key = tuple(row), count
        if key not in cache:
            v, w = [flow["evaluate"](*flow["binary_data"](
                *example(sparse, s, [(row, count)]))) for s in (0, 1)]
            zero = divide(add(shift(v, 2), shift(w, 0, -1)), {4: 1, 3: -1, 2: 1, 1: -1})
            nonzero = divide(add(v, shift(w, 0, -1)), {4: 1, 3: -1, 1: -1, 0: 1})
            cache[key] = zero, nonzero
        return cache[key]

    def compare(center, petals, witness=None, losses=None, degree=None):
        word, signs = example(sparse, center, petals)
        data = cycles["analyze"](word, signs)
        proof, = data["summands"]
        assert not data["erased"] and proof["v2"] == proof["v3"] == 0
        assert data["result"] == "Jones differs from one"
        a, b = {1: 1, 3: 1}, {0: 1, 3: -1}
        for row, count in petals:
            v, w = functions(row, count)
            a, b = mul(a, v), mul(b, w)
        poly = divide(add(a, shift(b, 2*center)), {1: 1, 0: 1})
        assert poly != {0: 1}
        if witness:
            assert proof["positive_real_zero"] == witness
            assert poly[max(poly)] < 0
        else:
            assert proof["clique_bouquet"]["degree_losses"] == losses
            assert proof["degree_factor"] == 0
            assert (proof["degree"], proof["leading_coefficient"]) == degree
            assert degree == (max(poly), poly[max(poly)])
        return poly

    large = [([4, 2, 2], 2), ([1, 1, 1], 2)]
    poly = compare(1, large, witness=[0])
    assert len(example(sparse, 1, large)[1]) == 60
    assert min(poly) == -32 and max(poly) == 16 and poly[16] == -1
    assert [sum(j**i*a for j, a in poly.items()) for i in range(6)] == [
        1, 0, 0, 0, 0, -984*factorial(5)]
    # A second attachment vertex rules out the bouquet test.
    proof, = cycles["analyze"](*example(sparse, 1, large, True))["summands"]
    assert proof["positive_real_zero"] == [0] and "clique_bouquet" not in proof
    compare(2, [([3, 3, 2], 0), ([0, 1, 1], 0)], witness=[0, 1])
    compare(3, [([3, 2, 2], 0), ([1, 1, 0], 0)], witness=[0, 1, 2])
    compare(0, [([3, 2, 1], 0)]*2, losses=[5, 5], degree=(4, 1))
    compare(0, [([3, 2, 1], 2)]*4, losses=[3]*4, degree=(14, 1))
    compare(0, [([3, 1, 2], 2)]*2, losses=[5, 5], degree=(4, 4))
    compare(0, [([3, 2, 1], 0), ([2, 1], 0), ([1], 0)], losses=[5, 4, 2], degree=(3, 1))
    compare(1, [([3, 2, 0], 0), ([2, 1], 0)], losses=[4, 4], degree=(3, 2))
    compare(2, [([3, 1, 0], 0), ([2, 1], 0)], losses=[2, 4], degree=(5, 1))


if __name__ == "__main__":
    check_diagrams(run_path(str(Path(__file__).with_name("jones-sparse-cycles.py"))))
    print("Verified the three real zero tests and the leading terms on six bouquets.")
