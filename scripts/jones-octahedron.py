#!/usr/bin/env python3
"""Check symbolic Laurent identities for the octahedral knot projection.

Each state is a subset of the six K4 edges. The seven variables are
independent. There is no search over twists. See notes/jones-six-labels.md.
"""

from collections import defaultdict


class Poly(dict):
    """Integer Laurent ring in X and six box variables."""

    def __init__(self, value=0):
        if isinstance(value, int):
            value = {(0,)*7: value}
        super().__init__((k, v) for k, v in value.items() if v)

    def __add__(self, other):
        out = defaultdict(int, self)
        for k, v in Poly(other).items():
            out[k] += v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        out = defaultdict(int)
        other = Poly(other)
        for a, s in self.items():
            for b, t in other.items():
                out[tuple(i+j for i, j in zip(a, b))] += s*t
        return Poly(out)

    __rmul__ = __mul__

    def inverse(self):
        ((k, v),) = self.items()
        assert v == 1
        return Poly({tuple(-j for j in k): 1})

    def odd(self, parity):
        return Poly({k: v for k, v in self.items()
                     if sum(i*j for i, j in zip(k, (1, *parity))) % 2})


X, *boxes = [Poly({tuple(int(i == j) for j in range(7)): 1}) for i in range(7)]
Y = X + X.inverse()
D = 2-Y
powers = [Poly(1)]
for _ in range(4):
    powers.append(powers[-1]*D)


def circles(edges, chosen):
    """Boundary circles of the spanning plane subgraph of K4."""
    component = list(range(4))
    for j, (u, v) in enumerate(edges):
        if chosen >> j & 1:
            component = [component[u] if x == component[v] else x for x in component]
    return 2*len(set(component))-4+chosen.bit_count()


def residual(edges, seifert, weights):
    """D^2 (V-1). A set bit means use the other smoothing."""
    assert circles(edges, seifert) == 3
    total = -powers[2]
    for mask in range(64):
        twice = mask.bit_count()-3+circles(edges, seifert ^ mask)
        assert 0 <= twice <= 8 and twice % 2 == 0
        term = powers[twice//2]
        for j, w in enumerate(weights):
            term = term*(w if mask >> j & 1 else 1-w)
        total = total+term
    return total


def odd_test(poly, parity, expected):
    # Multiply out the conjugate of D-1 = 1-Y to avoid any division.
    lhs = ((2+Y)*(1+Y)*poly).odd(parity)
    assert lhs == Y*(1-Y*Y)*expected


def theta(a, b, c, k):
    return 1-a*b-b*c-c*a+k*a*b*c


def knot_parities(edges, seifert):
    """Local pairing check, independent of the two-form calculation.

    A port of the medial projection is marked by the K4 edge, its
    endpoint and an incident face (named by the missing vertex).
    """
    exterior, smooth, opposite, other = {}, {}, {}, {}
    for i, edge in enumerate(edges):
        faces = set(range(4))-set(edge)
        for u in edge:
            v, = set(edge)-{u}
            for f in faces:
                g, = faces-{f}
                j, = [j for j, e in enumerate(edges) if i != j and u in e and f not in e]
                p = (i, u, f)
                exterior[p] = (j, u, f)
                opposite[p] = (i, v, g)
                selected, unselected = (i, v, f), (i, u, g)
                if seifert >> i & 1:
                    smooth[p], other[p] = selected, unselected
                else:
                    smooth[p], other[p] = unselected, selected

    out = set()
    for mask in range(64):
        parity = tuple(mask >> i & 1 for i in range(6))
        p = next(iter(exterior))
        incoming = set()
        while p not in incoming:
            incoming.add(p)
            p = exterior[opposite[p] if parity[p[0]] else other[p]]
        if len(incoming) == 12 and not any(smooth[p] in incoming for p in incoming):
            out.add(parity)
    return out


def check():
    # A triangle and its complementary star.
    triangle = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]
    p = residual(triangle, 7, boxes)
    assert knot_parities(triangle, 7) == {(0,)*6, (1,)*3+(0,)*3, (0,)*3+(1,)*3}
    for left, right in [(0, 0), (1, 0), (0, 1)]:
        odd_test(p, [left]*3+[right]*3,
                 -theta(*boxes[:3], Y if left else 2)*theta(*boxes[3:], Y if right else 2))

    # The single selected edge 01, joining the two degree-three vertices.
    diamond = [(0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 1)]
    assert knot_parities(diamond, 32) == {(1, 1, 0, 0, 1, 0), (0, 0, 1, 1, 1, 0)}
    a, b, u, v, c, h = boxes
    p = residual(diamond, 32, boxes)
    odd_test(p, [1, 1, 0, 0, 1, 0],
             (h-1)*((1-a*b)*(1-u*v)+(u+v-2*u*v)*c*(Y*a*b-a-b)))

    def sym(w):
        return w+w.inverse()

    balanced = residual(diamond, 32, [a, a.inverse(), u, u.inverse(), c, h])
    assert balanced == (D-1)*c*((1-h)*(sym(a)-Y)*(sym(u)-Y)+h*D*(sym(a*u)-Y))
    print("Octahedral identities passed for independent Laurent variables.")


if __name__ == "__main__":
    check()
