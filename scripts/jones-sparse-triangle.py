#!/usr/bin/env python3
"""Check the one-triangle obstruction of notes/jones-sparse-triangle.md.

For input diagrams use jones-sparse-cycles.py, which handles erasures.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial
from pathlib import Path
from runpy import run_path

sparse = run_path(str(Path(__file__).with_name("jones-sparse-negative.py")))

# Contributions of (6), (9) with c=1, and (8) with i=o.
table = {(0, 0, 1): (-102, 0, -72),
         (1, 1, 1): (-138, 36, -84),
         (0, 0, 3): (-140, 0, -84),
         (1, 1, 3): (-194, 54, -96)}


def cycles(ns, length):
    """Unoriented simple cycles, starting with their smallest vertex."""
    def extend(path):
        start, end = path[0], path[-1]
        if len(path) == length:
            if start in ns[end] and path[1] < end:
                yield path
            return
        for u in ns[end]:
            if u > start and u not in path:
                yield from extend(path+[u])
    for i in range(len(ns)):
        yield from extend([i])


def coefficients(edges, sets, x):
    """Assume the two equations (1), including after the extra leaf reduction."""
    ns = [set() for _ in x]
    for i, j in edges:
        ns[i].add(j)
        ns[j].add(i)
    only, = cycles(ns, 3)
    tri = set(only)
    c = sum(set(s) == tri for s in sets)
    lengths = Counter(e for s in sets for e in combinations(sorted(s), 2))
    broken = set(lengths)-set(edges)
    assert len(broken) <= 1
    ends = set(next(iter(broken))) if broken else set()
    a = {e: lengths[e] for e in edges}
    assert all(v == 0 or v % 2 for v in a.values())
    costs = {e: 3*(v*v-1)//4 if v else 0 for e, v in a.items()}
    tri_a = tuple(sorted(v for e, v in a.items() if set(e) <= tri))
    assert sum(x) == len(edges) and sum(k*(k-1) for k in x)+len(ends) == 2
    p = x.index(2) if 2 in x else None
    o = x.index(0) if 0 in x else None
    assert (p is None) == bool(ends)
    contact = o in (ends if ends else ns[p])
    short = False
    if ends:
        u, v = ends
        short = bool(ns[u] & ns[v])
    fourth = (-9+3*sum(tri_a)-6*c+sum(costs.values())
              +18*(sum(1 for _ in cycles(ns, 4))+short)
              +12*((p in tri)-(o in tri)+contact))
    if fourth:
        return 4, fourth
    assert not short and p not in tri and c in (0, 1)
    base, correction, vertex = table[tri_a]
    fifth = base+c*correction+60*contact+30*sum(1 for _ in cycles(ns, 5))
    if o in tri:
        fifth += vertex+12*c
    elif o is not None and ns[o] & tri:
        fifth -= 24
    for (i, j), cost in costs.items():
        fifth += cost*(2-a[i, j]+2*(x[i]+x[j]-2))
        if {i, j} <= tri:
            fifth -= 8*cost//3
    if ends:
        fifth += 30*sum(j in ns[i] for i in ns[u] for j in ns[v])
        fifth += 24*int(bool(ends & tri))
        if o is not None:
            fifth += 24*len(ns[o] & ends)
    else:
        fifth += 24*len(ns[p] & tri)
        if o is not None:
            fifth += 24*len(ns[o] & ns[p])
    assert fifth < 0
    return 5, fifth


def detect(word, signs, info):
    """Called after erasures, connectivity and both derivative tests."""
    pairs = [(i-1, j-1) for i, j in info["pairs"]]
    ns, _, _ = sparse["two"]["directed"](word, signs)
    J = {i for i, s in enumerate(signs) if s > 0}.difference(*pairs)
    support = {j: tuple(i for i, (u, _) in enumerate(pairs) if u in ns[j]) for j in J}
    edges = list(info["edges"])
    x = [-d//2 for d in info["D"]]
    blocks = [b for b in sparse["components"](J, ns) if len(b) > 1]
    sets = [support[j] for j in J if not ns[j] & J]
    if blocks:
        block, = blocks
        assert info["component_variations"] == [4] and not info["positive_gap"]
        i, = set().union(*(support[j] for j in block))
        attached = {j for j in block if support[j]}
        assert len(block) in (3, 4) and len(attached) in (2, 3)
        assert any((v in ns[u]) == (len(block) == 3) for u, v in combinations(attached, 2))
        # Two attached members become the pair at the additional leaf.
        p = len(pairs)
        edges.append((i, p))
        x.append(2)
        if len(attached) == 3:
            sets.append((i, p))
        info = dict(info, extra_leaf=dict(parent=i, size=len(block), attached=len(attached)))
    k, value = coefficients(edges, sets, x)
    return dict(info, result="Jones differs from one", order=k, coefficient=value)


def example():
    return sparse["expand"]([4, 0, 1, 4, 5, 6, 7, 3, 2, 7, 6, 5, 3, 0, 1, 2],
                            [0]*4, [3, 3, 9, 1])


class Taylor:
    """Rational coefficients through degree five. Negative powers require a unit."""

    def __init__(self, value):
        self.c = value if isinstance(value, list) else [Fraction(value)]+[Fraction(0)]*5

    def __add__(self, other):
        if not isinstance(other, Taylor):
            other = Taylor(other)
        return Taylor([x+y for x, y in zip(self.c, other.c)])

    def __neg__(self):
        return Taylor([-x for x in self.c])

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        if not isinstance(other, Taylor):
            other = Taylor(other)
        return Taylor([sum(self.c[i]*other.c[j-i] for i in range(j+1)) for j in range(6)])

    __rmul__ = __mul__
    __radd__ = __add__

    def __pow__(self, n):
        if n < 0:
            inv = []
            for j in range(6):
                inv.append(((j == 0)-sum(inv[i]*self.c[j-i] for i in range(j)))/self.c[0])
            return Taylor(inv)**(-n)
        if n == 0:
            return Taylor(1)
        if n == 1:
            return self
        half = self**(n//2)
        return half*half*(self if n % 2 else 1)

    def __truediv__(self, other):
        return self*other**-1


def check_series():
    X = Taylor([Fraction(-1, factorial(i)) for i in range(6)])
    q = 2-X-X**-1
    C = (1-X**2)/q
    H = C+X**2
    B = (q-1)*C
    L = H*(1-X**-2)
    Z = H+B*X**2
    Z2 = H+B*X**4
    P = B*X**2/Z
    g, f = X**-2-1, X**2-1
    u = (X**-4+(q-2)*X**-2)/(q-1)-1
    assert (1+P**2*u-Z2/Z**2).c == [0]*6
    assert (P**2*u*(1-P)*g/(1+P*g)).c == [0]*4+[12, 60]
    assert (P*(1-P)*L*g*f/((1+P*g)*(1+P*f))).c == [0]*4+[12, 60]
    for a in (1, 3, 5, 7):
        cost = 3*(a*a-1)//4
        gamma = Z*X**-4*(X**(-2*a)-X**-2+(q-2)*(X**-a-X**-1))/(q-1)
        assert (P**2*gamma).c == [0]*4+[cost, (2-a)*cost]
        assert (P*(1-P)*L**2*gamma).c == [0]*5+[-8*cost//3]
    for lengths, (base, correction, vertex) in table.items():
        A = sum(lengths)
        term = (q-2)*(q*C**2*X**-4)**(lengths.count(0)//2)
        for a in lengths:
            if a:
                term *= C*X**(-2-2*a)*(1-X**a)
        T = L**3+term
        assert (Z2/Z**2*(1+T)).c == [1, 0, 0, 0, -9+3*A, base]
        assert (g/(1+P*g)*((1-2*P)*L**3+(1-P)*term)).c == [0]*4+[-12, vertex]
        if all(lengths):
            delta = (X**(-2*A)*(X**4-1)
                     +(q-2)*sum(X**(-A-a)*(X**2-1) for a in lengths)
                     +(q-2)*(q-4)*X**-A*(X-1))
            assert (P**3*Z**3*X**-12*delta/(q-1)**2).c == [0]*4+[-6, correction]


def self_test():
    flow = sparse["flow"]

    def compare(poly, order, value):
        assert all(sum(c*i**d for i, c in poly.items()) == 0 for d in range(1, order))
        assert sum(c*i**order for i, c in poly.items()) == factorial(order)*value

    def binary(edges, sets, x):
        # Build the form independently, without a plane word. Take chi=0.
        n = len(x)
        rows = [0]*(2*n)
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
            toggle(i, n+i)
            totals[1 << (n+i)] = 2
            totals[1 << i] = -b[i]
        compare(flow["evaluate"](rows, totals), *coefficients(edges, sets, x))

    word, signs = example()
    data = detect(word, signs, sparse["analyze"](word, signs))
    assert (data["order"], data["coefficient"]) == (5, -96)
    compare(flow["evaluate"](*flow["binary_data"](word, signs)), 5, -96)
    # Triangle and square, each seeing the old pair at two or three vertices.
    for size, attached, patch in [(3, 2, [8, 6, 7, 8, 2, 6, 7]),
                                  (3, 3, [6, 7, 8, 2, 6, 7, 8]),
                                  (4, 2, [8, 9, 6, 7, 9, 8, 2, 7, 6]),
                                  (4, 3, [9, 6, 7, 9, 8, 2, 7, 6, 8])]:
        base = [3, 0, 1, 3, 4]+patch+[0, 4, 5, 1, 2, 5]
        word, signs = sparse["expand"](base, [0]*3, [4, 4, 6+attached])
        data = detect(word, signs, sparse["analyze"](word, signs))
        assert data["extra_leaf"] == dict(parent=2, size=size, attached=attached)
        assert (data["order"], data["coefficient"]) == (5, -138)
        compare(flow["evaluate"](*flow["binary_data"](word, signs)), 5, -138)
    tri = [(0, 1), (0, 2), (1, 2)]
    tail = tri+[(2, 3)]
    binary(tri, [(0, 1)], [2, 1, 0])
    binary(tail, [(0, 1, 2)]+[(2, 3)]*3, [1, 1, 0, 2])
    binary(tri, tri+[(0, 3)]*2, [0, 1, 1, 1])
    binary(tail, [(0, 1, 2), (0, 2, 3), (0, 3), (0, 2)], [1]*4)
    binary(tail+[(3, 4)], [(0, 1, 2), (3, 4)]+[(2, 3)]*3+[(0, 4)]*2, [1]*5)
    check_series()
    print("Verified the Taylor table, both cases of (1) and all four extra leaf reductions.")


if __name__ == "__main__":
    self_test()
