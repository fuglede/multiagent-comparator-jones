#!/usr/bin/env python3
"""Check the tree of triangles calculation in notes/jones-triangle-tree.md.

Use jones-sparse-cycles.py for the diagram interface and reductions.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial
from pathlib import Path
from runpy import run_path

many = run_path(str(Path(__file__).with_name("jones-many-triangles.py")))
degree = run_path(str(Path(__file__).with_name("jones-pair-degree.py")))
determinant = run_path(str(Path(__file__).with_name("jones-triangle-determinant.py")))
sparse = many["sparse"]


def promote(edges, sets, x):
    """Join components via paths and stars. Separate the missing-pair corrections."""
    es = set(edges)
    missing = Counter()
    retained = []
    triples = Counter()
    extra = Counter()
    duplicates = Counter()
    for s in sets:
        pairs = set(combinations(sorted(s), 2))
        absent = pairs-es
        if not absent:
            retained.append(s)
            continue
        missing.update(absent)
        if len(absent) == 1:
            # Each missing triple contributes six, counted once even
            # when repeated. A four-set also restores two true triples.
            (u, v), = absent
            rest = sorted(set(s)-{u, v})
            assert len(rest) <= 2
            extra.update((u, v, w) for w in rest)
            if len(rest) == 2:
                # The two triples use the edge on rest twice. Subtract
                # its duplicate below, after collecting all labels.
                retained.extend([tuple(sorted([u]+rest)), tuple(sorted([v]+rest))])
                duplicates[tuple(rest)] += 1
            else:
                retained.extend(sorted(pairs-absent))
        elif len(s) == 3:
            triples[tuple(sorted(s))] += 1
            retained.extend(sorted(pairs-absent))
        else:
            raise ValueError("unexpected support with multiple missing pairs")
    edges, x = edges[:], x[:]
    correction = 6*len(extra)
    if extra:
        ns = many["graph"](edges, len(x))
        for (u, v, w), k in extra.items():
            # The two centered edges to another common neighbor survive
            # precisely if it is nonadjacent to the third vertex.
            others = (ns[u] & ns[v]) - ns[w] - {w}
            correction += 6*k*len(others)
    if triples:
        assert not extra
        (s, k), = triples.items()
        assert k in (1, 2)
        pairs = set(combinations(s, 2))
        present = pairs & es
        if not present:
            # One copy would give all seven nonzero columns on three rows.
            assert k == 2
            edges.extend((i, len(x)) for i in s)
            x.append(3)
            missing.subtract({edge: 2 for edge in pairs})
        elif len(present) == 1:
            (v, w), = present
            ns = many["graph"](edges, len(x))
            a = sum(v in label and w in label for label in retained)
            correction = 3*k*(a-1)+6*k*len(ns[v] & ns[w])
        else:
            raise ValueError("unexpected nonclique triple")
    for (i, j), count in missing.items():
        assert count % 2 == 0
        for _ in range(count//2):
            edges.extend([(i, len(x)), (j, len(x))])
            x.append(2)
    if duplicates:
        retained = Counter(retained)
        retained.subtract(duplicates)
    return edges, retained, x, correction


def detect(word, signs, info):
    """Called for a connected interlacement graph with triangles and c2=c3=0."""
    t = info["triangles"]
    overlaps = []
    reduction = {}
    data = many["prepare"](word, signs, info, overlaps, reduction)
    if data is None:
        if "triangle_obstruction" in reduction:
            return degree["detect"](word, signs, dict(info, **reduction))
        return info
    edges, sets, x = data
    enlarged = promote(edges, sets, x)
    if reduction:
        info = dict(info, **reduction)
    if "seven" in reduction:
        assert not overlaps
        fourth, fifth = many["coefficients"](*enlarged, seven=reduction["seven"])
        assert fifth < 6*fourth
        return dict(info, result="Jones differs from one", fourth=fourth, fifth=fifth,
                    order=4 if fourth else 5, coefficient=fourth or fifth)
    if overlaps:
        i, j, p, subtract = overlaps[0]
        ns = many["graph"](enlarged[0], len(enlarged[2]))
        diamond = j in ns[i] and len(ns[i] & ns[j]) >= 2
        assert x[p] == 3 and not enlarged[3]
        fourth, fifth = many["coefficients"](*enlarged, subtract=(i, j) if subtract else None)
        assert fifth < 6*fourth
        return dict(info, result="Jones differs from one", overlap=[i, j], diamond=diamond,
                    subtracted_label=subtract, fourth=fourth, fifth=fifth,
                    order=4 if fourth else 5, coefficient=fourth or fifth)
    fourth, fifth = many["coefficients"](*enlarged)
    labels = enlarged[2]
    twins = reduction.get("twins", [])
    first = len(info["pairs"])+len(twins)
    new_vertices = len(x)-first
    new_paths = sum(j >= first for _, j in edges)-new_vertices
    result = dict(info, fourth=fourth, fifth=fifth,
                  extra_leaves=new_vertices-2*new_paths, extra_paths=new_paths,
                  new_marks=labels[len(x):].count(2))
    if 3 in labels:
        if 3 in x:
            result["exceptional_pair"] = (info["pairs"]+twins)[x.index(3)]
        else:
            result["exceptional_star"] = True
        ns = many["graph"](enlarged[0], len(labels))
        loss = sum(26*f+gain for f, gain in many["block_savings"](ns, 90))
        assert 3*fifth-19*fourth <= 3*(8*t-82-loss)
    if fourth or fifth:
        return dict(result, result="Jones differs from one", order=4 if fourth else 5,
                    coefficient=fourth or fifth)
    assert 3 in labels and t >= 15 and not enlarged[3]
    ns = many["graph"](enlarged[0], len(labels))
    if any(len(ns[i] & ns[j]) > 1 for i, j in enlarged[0]):
        if many["two_trees"]["elimination"](ns) is None:
            assert t >= 20
            if not many["two_trees"]["locally_forest"](ns):
                assert t >= 37
            divisors = large_block_divisors(ns, enlarged[1], labels)
            assert divisors
            return dict(result, result="Jones differs from one", order_at_least=6,
                        determinant_divisors=divisors)
        # A block with a shared edge needs two boundary colors.
        poly = many["two_trees"]["polynomial"](*enlarged[:3])
        det = abs(sum(c*(-1 if i % 2 else 1) for i, c in poly.items()))
        assert det > 1
        order, coefficient = first_term(poly)
        assert order >= 6
        return dict(result, result="Jones differs from one", order=order,
                    coefficient=coefficient, determinant=det)
    blocks = rooted_blocks(enlarged[0], len(labels), labels.index(3))
    certificate = determinant["bounds"](blocks, enlarged[1], labels, 0)
    assert certificate["divisors"]
    result["determinant_divisors"] = certificate["divisors"]
    poly = polynomial(*enlarged[:3])
    verify_divisors(poly, certificate)
    order, coefficient = first_term(poly)
    assert order >= 6
    return dict(result, result="Jones differs from one", order=order, coefficient=coefficient)


def large_block_divisors(ns, sets, x):
    """Recognize the four determinant obstructions with arbitrary large blocks."""
    pieces = list(many["triangle_pieces"](ns))
    vertices = [set().union(*edges) for edges in pieces]
    incident = [[] for _ in x]
    for k, block in enumerate(vertices):
        for v in block:
            incident[v].append(k)
    lengths = Counter(e for s in sets for e in combinations(sorted(s), 2))
    triples = Counter(tuple(sorted(s)) for s in sets if len(s) == 3)
    root = x.index(3)
    stack = [(root, None)]
    seen = {root}
    order = []
    while stack:
        v, parent = stack.pop()
        for k in incident[v]:
            if k != parent:
                order.append((v, k))
                children = vertices[k]-{v}
                if not seen.isdisjoint(children):
                    raise ValueError("the pieces do not form a tree of blocks")
                seen.update(children)
                stack.extend((j, k) for j in children)
    assert len(order) == len(pieces) and len(seen) == len(ns)

    children = [[] for _ in x]
    factors = set()
    for v, k in reversed(order):
        block = vertices[k]
        other = block-{v}
        kind = "other"
        if len(block) == 2:
            j, = other
            if lengths[pieces[k][0]] <= 1:
                if not children[j]:
                    kind = "plain" if x[j] == 1 else "mark"
                elif x[j] == 1 and children[j] == ["A1"]:
                    kind = "U1"
        elif len(block) == 3 and all(x[j] == 1 for j in other):
            size = sum(lengths[e] for e in pieces[k])-2*triples[tuple(sorted(block))]
            if size == 1 and all(children[j] in ([], ["mark"]) for j in other):
                marks = sum(bool(children[j]) for j in other)
                kind = "A"+str(marks)
                if marks != 1:
                    factors.add(7 if not marks else 37)
        if kind != "plain":
            children[v].append(kind)
    for row in children:
        for kind, p in determinant["first"].items():
            if row.count(kind) >= 2:
                factors.add(abs(p))
    return sorted(factors)


def verify_divisors(poly, certificate):
    value = sum(c*(-1 if i % 2 else 1) for i, c in poly.items())
    assert all(value % d == 0 for d in certificate["divisors"])


flow = sparse["flow"]
add, mul, shift = flow["add"], flow["mul"], flow["shift"]
q = flow["loop_squared"]
nonzero = add(q, {0: -1})
others = add(q, {0: -2})


def difference(poly, step):
    """Multiply by 1-X^step."""
    return add(poly, shift(poly, step, -1))


def positive(values, length, active):
    """Weighted sum of values over child colors, with a pair label."""
    zero, other = values
    total = add(zero, mul(nonzero, other))
    return add(shift(total, length), difference(values[active], length))


def triangle_value(left, right, a, b, c, k, active):
    """Edges have lengths a,b from the parent and c between the two children.

    k counts labels on all three vertices. Condition on the parent color.
    """
    if not a and not b:
        assert c and not k
        factor = {0: -1} if active else nonzero
        u = add(left[0], mul(factor, left[1]))
        v = add(right[0], mul(factor, right[1]))
        diag = add(mul(left[0], right[0]), mul(nonzero, mul(left[1], right[1])))
        return add(shift(mul(u, v), c), difference(diag, c))
    if not c:
        assert not k and bool(a) != bool(b)
        if a:
            left, right, b = right, left, a
        u = add(left[0], shift(left[1], 0, -1))
        return add(mul(u, positive(right, b, active)), mul(q, mul(left[1], right[active])))
    assert a and b and min(a, b, c) >= k

    def classes(values, length):
        # Zero, the parent (if active), and all other active colors.
        return (shift(values[0], (length-k)*active), values[1], shift(values[1], length-k))

    u, v = classes(left, a), classes(right, b)
    product = mul(positive(left, a-k, active), positive(right, b-k, active))
    tail = mul(others if active else nonzero, mul(u[2], v[2]))
    diag = add(mul(u[0], v[0]), tail)
    if active:
        diag = add(diag, mul(u[1], v[1]))
    total = add(shift(product, c-k), difference(diag, c-k))
    if not k:
        return total
    # A zero sum of all three colors swaps the first two classes when active.
    special = diag
    if active:
        special = shift(add(mul(u[0], v[1]), mul(u[1], v[0]), tail), c-k)
    return add(shift(total, k), difference(special, k))


def divide(poly):
    """Exact Laurent division by X-1."""
    result = {}
    carry = 0
    for i in range(max(poly), min(poly)-1, -1):
        carry += poly.get(i, 0)
        if carry:
            result[i-1] = carry
    assert not carry
    return result


def rooted_blocks(edges, n, root=0):
    """List the blocks in parent-first order, with the parent first in each."""
    ns = many["graph"](edges, n)
    blocks = []
    order = [root]
    seen = {root}
    for i in order:
        for j in sorted(ns[i]):
            if j in seen:
                continue
            common = ns[i] & ns[j]
            block = (i, j, *sorted(common))
            assert len(common) <= 1 and not (common & seen)
            blocks.append(block)
            seen.update(block)
            order.extend(block[1:])
    assert len(seen) == n and sum(1 if len(b) == 2 else 3 for b in blocks) == len(edges)
    return blocks


def polynomial(edges, sets, x):
    """Exact V(t) on a tree of bridges and triangles, with clique labels."""
    n = len(x)
    ns = many["graph"](edges, n)
    lengths = Counter(e for s in sets for e in combinations(sorted(s), 2))
    triples = Counter(tuple(sorted(s)) for s in sets if len(s) == 3)
    incidence = Counter(i for s in sets for i in s)
    assert set(lengths) <= set(edges)
    blocks = rooted_blocks(edges, n)

    def length(i, j):
        return lengths[tuple(sorted((i, j)))]

    # Clear one X-1 at every site. (X-1)H=X+X^3, (X-1)C=X+X^2.
    values = []
    for i in range(n):
        exponent = 2*x[i]-2*len(ns[i])-incidence[i]
        values.append(({1: 1, 3: 1}, shift({1: 1, 2: 1}, exponent)))
    for block in reversed(blocks):
        i, j = block[:2]
        a = length(i, j)
        if len(block) == 2:
            if a:
                message = [positive(values[j], a, flag) for flag in (0, 1)]
            else:
                u, v = values[j]
                message = [add(u, mul(nonzero, v)), add(u, shift(v, 0, -1))]
        else:
            p = block[2]
            k = triples[tuple(sorted(block))]
            message = [triangle_value(values[j], values[p], a, length(i, p), length(j, p), k, flag)
                       for flag in (0, 1)]
        values[i] = tuple(mul(u, v) for u, v in zip(values[i], message))
    poly = add(values[0][0], mul(nonzero, values[0][1]))
    for _ in range(n):
        poly = divide(poly)
    return {i: (-v if i % 2 else v) for i, v in poly.items()}


def first_term(poly):
    """First nonzero coefficient at t=exp(h) for a nonconstant knot polynomial."""
    for k in range(1, len(poly)+1):
        moment = sum(c*i**k for i, c in poly.items())
        if moment:
            assert moment % factorial(k) == 0
            return k, moment//factorial(k)
    raise ValueError("constant polynomial")


def check_series():
    Taylor = many["triangle"]["Taylor"]
    X = Taylor([Fraction(-1, factorial(i)) for i in range(6)])
    q = 2-X-X**-1
    C = (1-X**2)/q
    H = C+X**2
    B = (q-1)*C
    L = H*(1-X**-2)
    Z = H+B*X**2
    P = B*X**2/Z
    assert (H+B-1).c == [0]*6
    assert ((H+B*X**6)/Z**3-((H+B*X**4)/Z**2)**3).c == [0]*4+[-12, -102]
    f = (X**2-1)/(1+P*(X**2-1))
    for r in (-1, 1, 2):
        g = (X**(2*r)-1)/(1+P*(X**(2*r)-1))
        assert g.c[:3] == [0, 2*r, 2*r*r]
        assert (P*(1-P)*L*g*f).c == [0]*4+[-12*r, -12*r*(6+r)]
    for a, b, k in [(1, 1, 1), (3, 5, 1), (3, 3, 2), (5, 7, 2)]:
        A = a+b+2
        delta = (X**(-2*A)*(X**(4*k)-1)
                 +(q-2)*sum(X**(-A-v)*(X**(2*k)-1) for v in (a, b, 2))
                 +(q-2)*(q-4)*X**-A*(X**k-1))
        assert (P**3*Z**2*X**-8*delta/(q-1)**2).c == [0]*5+[6]


def compare(edges, sets, x):
    """Evaluate the original binary form, before introducing new marks."""
    n = len(x)
    rows = [1 << ((i+n) % (2*n)) for i in range(2*n)]
    totals = Counter()
    b = [-2*v for v in x]

    def toggle(i, j):
        rows[i] ^= 1 << j
        rows[j] ^= 1 << i

    for i, j in edges:
        toggle(i, j)
        b[i] += 2
        b[j] += 2
    for s in sets:
        for i, j in combinations(s, 2):
            toggle(i, j)
        for i in s:
            b[i] += 1
        totals[sum(1 << i for i in s)] += 1
    for i in range(n):
        totals[1 << (n+i)] = 2
        totals[1 << i] = -b[i]
    enlarged = promote(edges, sets, x)
    coefficients = many["coefficients"](*enlarged)
    poly = flow["evaluate"](rows, totals)
    triangles = sum(1 for _ in many["cycles"](many["graph"](edges, n), 3))
    if len(enlarged[0])-len(enlarged[2])+1 == triangles:
        ns = many["graph"](enlarged[0], len(enlarged[2]))
        if all(len(piece) <= 3 for piece in many["triangle_pieces"](ns)):
            assert polynomial(*enlarged[:3]) == poly
        elif many["two_trees"]["elimination"](ns) is not None:
            assert many["two_trees"]["polynomial"](*enlarged[:3]) == poly
    for d, coeff in enumerate([1, 0, 0, 0, *coefficients]):
        assert sum(c*i**d for i, c in poly.items()) == factorial(d)*coeff
    return coefficients


def example():
    # Two triangles at the exceptional zero. Each has one marked vertex.
    base = [3, 4, 1, 2, 0, 5, 1, 2, 5, 6, 3, 4, 6, 0]
    return sparse["expand"](base, [0]*5, [8, 1, 3, 1, 3])


def self_test():
    check_series()
    tri = [(0, 1), (0, 2), (1, 2)]
    tail = tri+[(2, 3)]
    both = tri+[(0, 3), (0, 4), (3, 4)]
    word, signs = example()
    info = detect(word, signs, sparse["analyze"](word, signs))
    assert (info["fourth"], info["fifth"]) == compare(both, [(1, 2), (3, 4)], [0, 2, 1, 2, 1])
    compare(both, [(1, 2), (3, 4)], [2, 0, 2, 1, 1])
    compare(tri, [(0, 2)]*3, [0, 1, 2])
    compare(tri, [(0, 1, 2)]*2+tri, [0, 2, 1])
    compare(tail, tri+[(2, 3)]*3, [0, 1, 1, 2])
    compare(tail, [(0, 2, 3), (0, 3)], [1]*4)
    compare(tail, [(0, 2, 3)]*2+[(0, 2), (2, 3)], [1]*4)
    compare(tri, [(1, 2)]+[(0, 3)]*2, [1, 1, 1, 0])
    print("Verified length changes, missing-edge restorations and rooted triangle interactions.")


if __name__ == "__main__":
    self_test()
