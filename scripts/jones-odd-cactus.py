#!/usr/bin/env python3
"""Check notes/jones-odd-cactus.md and notes/jones-odd-networks.md.

Direct edge inclusion and exclusion with a partition on the live vertices.
The computation does not use tree costs, component matrices or planarity.
"""

from collections import Counter
from itertools import combinations, product
from math import factorial


def connected(edges):
    """Sum over connected choices, multiplying z**a-1 on each used edge."""
    remaining = Counter(v for u, w, a in edges for v in (u, w))
    states = {(): {0: 1}}
    for i, (u, v, rate) in enumerate(edges):
        remaining[u] -= 1
        remaining[v] -= 1
        following = {}
        for state, poly in states.items():
            blocks = [set(b) for b in state]
            for w in (u, v):
                if not any(w in b for b in blocks):
                    blocks.append({w})
            stops = [b for b in blocks if u in b or v in b]
            joined = [b for b in blocks if u not in b and v not in b]
            joined.append(set.union(*stops))
            for parts, terms in ((blocks, [(0, 1)]), (joined, [(rate, 1), (0, -1)])):
                # A component which leaves the frontier before the end
                # cannot be connected to the rest by any future choices.
                live = [tuple(sorted(w for w in b if remaining[w])) for b in parts]
                if not all(live) and (i+1 < len(edges) or len(parts) != 1):
                    continue
                key = tuple(sorted(b for b in live if b))
                target = following.setdefault(key, Counter())
                for shift, sign in terms:
                    for m, c in poly.items():
                        target[m+shift] += c*sign
        states = {k: {m: c for m, c in p.items() if c} for k, p in following.items()}
    return states.get((), {})


def moments(poly, degree):
    """Unscaled derivatives at z=-exp(h), h=0."""
    return [sum((-1 if m % 2 else 1)*c*m**k for m, c in poly.items())
            for k in range(degree+1)]


def square(a, b, x=2):
    return [(u, v, x if i == j else -x)
            for i, u in enumerate(a) for j, v in enumerate(b)]


def check(name, groups, sizes, degree):
    """Keys (k,j) denote the j-th square of cycle k. Other edges stay."""
    def evaluate(deleted):
        edges = [e for key, group in groups if key not in deleted for e in group]
        assert len(edges) == len({frozenset((u, v)) for u, v, _ in edges})
        return moments(connected(edges), degree)

    got = evaluate(set())
    total = 0
    for choices in product(*(range(k) for k in sizes)):
        tree = evaluate(set(enumerate(choices)))
        assert tree[:-1] == [0]*degree and tree[-1]*got[-1] > 0
        total += tree[-1]
    assert got == [0]*degree+[total]
    print(f"{name}: order {degree}, leading derivative {total}")


def triangle(k, left, right, base, short=False):
    """Two pairs at the shared node and two outside nodes."""
    a, b, c, d, e, f = range(base, base+6)
    return [
        (None, [(a, b, 1)] + ([] if short else [(b, c, 1)])),
        ((k, 0), square(left, (a, b))),
        (None, [(d, e, 1), (e, f, 1)]),
        ((k, 1), square((a, b) if short else (b, c), (e, f), -4)),
        ((k, 2), square((d, e), right)),
    ]


def networks():
    def tetrahedron(u, v, i):
        return [(u, i, 1), (v, i+1, 1)] + square((u, i), (v, i+1))

    def second(u, v, i):
        return [(u, i, 1), (u, v, 2), (i, v, -2)]

    def coefficient(edges, degree, target):
        assert moments(connected(edges), degree) == [0]*degree + [factorial(degree)*target]

    # Every edge of K4 becomes a tetrahedron, including edges on
    # several cycles. K4 has 16 spanning trees.
    edges = [e for i, (u, v) in enumerate(combinations(range(4), 2))
             for e in tetrahedron(u, v, 4+2*i)]
    coefficient(edges, 12, 4**6*(-4)**3*16)
    # All four levels. The successive tree factors are 2, 4 and 48.
    edges = ([(0, 1, 1), (0, 2, 4), (1, 2, -2)]
             + second(2, 3, 6) + second(0, 3, 7)
             + tetrahedron(2, 4, 8) + tetrahedron(3, 5, 10) + tetrahedron(4, 5, 12))
    coefficient(edges, 11, -2*((-2)**2*4**3)*2*4*48)
    # A zero signed tree sum raises the order on this triangle.
    coefficient([(0, 1, 4), (1, 2, 4), (0, 2, -2)], 3, 16)
    print("Network orders and coefficients agree at 12, 11 and 3.")


def main():
    # The same two vertices in both attachment pairs.
    pair = (0, 1)
    common = [(None, [(0, 1, 1)])] + triangle(0, pair, pair, 2)
    check("shared pair", common + triangle(1, pair, pair, 8), [3, 3], 16)

    # A vertex separating the attachment pairs, with a two-vertex
    # neighbor in each triangle. A bridge of cost two adds two orders.
    branch = ([(None, [(0, 1, 1), (0, 2, 1)])]
              + triangle(0, (0, 1), (0, 2), 5, short=True)
              + [(None, [(0, 3, 1), (0, 4, 1)])]
              + triangle(1, (0, 3), (0, 4), 11, short=True))
    check("separating vertex", branch, [3, 3], 16)
    check("with bridge", branch + [(None, [(0, 17, 2), (4, 17, -2)])], [3, 3], 18)

    # Four-cycle alternating sets of sizes two and three.
    four = [
        (None, [(0, 1, 1), (2, 3, 1), (3, 4, 1)]),
        ((0, 0), square((0, 1), (2, 3))),
        (None, [(5, 6, 1)]),
        ((0, 1), square((3, 4), (5, 6))),
        (None, [(7, 8, 1), (8, 9, 1)]),
        ((0, 2), square((5, 6), (7, 8), 4)),
        ((0, 3), square((8, 9), (0, 1), -6)),
    ]
    check("two successive links", four, [4], 12)
    networks()


if __name__ == "__main__":
    main()
