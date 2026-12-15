#!/usr/bin/env python3
"""Check the Laurent identities for a subdivided K4 and a cycle.

See notes/jones-genus-two-blocks.md. The six edge weights and X are
independent. The extra cycle is tested at both endpoints of its affine
dependence. No signed lengths are enumerated.
"""

from math import prod
from pathlib import Path
import runpy


def sibling(filename):
    return runpy.run_path(str(Path(__file__).with_name(filename)))


octahedron = sibling("jones-octahedron.py")
X, Y, D, boxes, powers = (octahedron[k] for k in ("X", "Y", "D", "boxes", "powers"))
flow = sibling("jones-seifert-flow.py")
exponent, echelon = flow["exponent"], flow["echelon"]


def check(edges, odd_count, expected):
    # Cut coordinates on K4, with vertex 0 fixed. Bit 3 is the cycle.
    vertex = [0, 1, 2, 4]
    labels = [vertex[u] ^ vertex[v] for u, v in edges]
    parity = [int(i < odd_count) for i in range(6)]
    M = prod(boxes)
    cuts = sum(prod(w for w, e in zip(boxes, labels) if (s & e).bit_count() % 2)
               for s in range(1, 8))
    inv = [w.inverse() for w in boxes]
    E = cuts - Y*M*sum(inv) + Y*(Y+1)*M
    F = 1 + (D-1)*E
    assert ((2+Y)*E).odd(parity) - Y == Y*M*expected(*inv)

    for i, q in enumerate(labels):
        omega = [8*((q >> j) & 1) for j in range(3)] + [q]
        J = omega.copy()
        for e in labels[:odd_count]:
            for j in range(3):
                if e >> j & 1:
                    J[j] ^= e
        full_rank = len(echelon(J)[0]) == 4
        assert full_rank == (i >= 3 if odd_count == 3 else i < 4)
        if not full_rank:
            continue

        # Contract q in the color graph. Parallel weights multiply.
        u, v = edges[i]
        groups = {}
        for (r, s), w in zip(edges, boxes):
            key = frozenset(u if x == v else x for x in (r, s))
            if len(key) == 2:
                groups[key] = groups.get(key, 1)*w
        a, b, c = groups.values()
        assert all(w.odd(parity) == w for w in (a, b, c))
        E0 = a*b + b*c + c*a - Y*a*b*c
        assert not E0.odd(parity)
        F0 = 1 + (D-1)*E0

        # Compare with the original binary formula at H=0 and H=1.
        omit, include = 0, 0
        for mask in range(64):
            missing = [e for j, e in enumerate(labels) if mask >> j & 1]
            weight = prod(1-w if mask >> j & 1 else w for j, w in enumerate(boxes))
            omit += weight*powers[exponent(omega, missing+[8])]
            include += weight*powers[exponent(omega, missing)]
        assert omit == F
        assert include == D*F0
        assert ((2+Y)*(1+Y)*(include-D*D)).odd(parity) == {}
        assert ((2+Y)*(1+Y)*(omit-D*D)).odd(parity) == (1-Y*Y)*Y*M*expected(*inv)


def triangle(a, b, c, u, v, w):
    return (a*b*c + a*(u+v*w) + b*(v+w*u) + c*(w+u*v) + 3*Y
            - a*b*c*u*v*w - 2*(a+b+c) - Y*(u+v+w))


def square(a, b, c, d, u, v):
    return (a*c + b*d + u*v + u*(a*b+c*d) + v*(b*c+d*a) + X*X + (X*X).inverse() + 4
            - a*b*c*d*u*v - Y*(a+b+c+d) - 2*(u+v))


if __name__ == "__main__":
    check([(1, 2), (2, 3), (3, 1), (0, 3), (0, 1), (0, 2)], 3, triangle)
    check([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)], 4, square)
    print("Both genus-two Laurent identities passed for every admissible attachment.")
