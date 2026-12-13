"""Exact fifth-root trace, discriminant and eigenline checks. No word bound."""

from collections import Counter


class E(tuple):
    """Integral coordinates in the basis 1, y, y^2, y^3, with Phi_5(y) = 0."""

    def __add__(a, b):
        if isinstance(b, int):
            return E((a[0] + b, *a[1:]))
        return E(i + j for i, j in zip(a, b))

    __radd__ = __add__

    def __neg__(a):
        return E(-i for i in a)

    def __sub__(a, b):
        return a + -b

    def __rsub__(a, b):
        return b + -a

    def __mul__(a, b):
        if isinstance(b, int):
            return E(b * i for i in a)
        coeff = [0] * 5
        for i, x in enumerate(a):
            for j, z in enumerate(b):
                coeff[(i + j) % 5] += x * z
        return E(z - coeff[4] for z in coeff[:4])

    __rmul__ = __mul__

    def bar(a):
        return sum((c * powers[-i] for i, c in enumerate(a)), zero)

    def real(a):
        assert a[1] == 0 and a[2] == a[3]
        return a[0] - a[2], -a[2]  # 1, r

    def norm(a):
        return real_norm(*(a * a.bar()).real())

    def residue(a):
        return sum(a) % 5


def real_norm(a, b):
    return a*a - a*b - b*b


one = E((1, 0, 0, 0))
zero = 0 * one
y = E((0, 1, 0, 0))
powers = [one, y, y*y, y*y*y, y*y*y*y]
r = y + y.bar()
assert powers[-1] * y == one and r*r == 1 - r


def trace_and_disc(u):
    t = (2 + r) * (2*r + powers[3] - powers[2] - u)
    assert (1 - r) * t + u - 2*r == powers[3] - powers[2]
    p = t * t.bar()
    cube = t*t*t
    disc = p*p - 4*(cube + cube.bar()) + 18*p - 27
    return t, disc.real()


def product(g, h):
    a, b, c, d = g
    e, f, k, l = h
    return a*e + b*k, a*f + b*l, c*e + d*k, c*f + d*l


def fold_image():
    generators = [(y, one, zero, one), (one, zero, -y, y)]
    todo = [(one, zero, zero, one)]
    seen = set(todo)
    for g in todo:
        for x in generators:
            h = product(g, x)
            if h not in seen:
                seen.add(h)
                todo.append(h)
                assert len(seen) <= 600
    assert len(seen) == 600
    return [g for g in todo if g[0]*g[3] - g[1]*g[2] == one]


def main():
    group = fold_image()
    reduced = {tuple(x.residue() for x in g) for g in group}
    assert len(group) == len(reduced) == 120
    counts = Counter(g[0] + g[3] for g in group)
    candidates = [-2*one, -1-r, -one, -r, zero, r, one, 1+r, 2*one]
    assert set(counts) == set(candidates)
    allowed = set()
    for u in candidates:
        t, (a, b) = trace_and_disc(u)
        # 0.618 < r < 0.619. The other embedding has sign given by the norm.
        assert 1000*a + min(618*b, 619*b) > 0
        n = real_norm(a, b)
        print(f"U={u.real()}, multiplicity {counts[u]:2}, D=({a},{b}), norm {n}")
        assert n != 0
        if n < 0:
            allowed.add(u)
    assert allowed == {-2*one, -one, r, 1+r}
    for u, eigen, norm in [(-one, y, 121), (1+r, -one, 5)]:
        t, _ = trace_and_disc(u)
        assert eigen*eigen*eigen - t*eigen*eigen + t.bar()*eigen - 1 == zero
        derivative = 3*eigen*eigen - 2*t*eigen + t.bar()
        assert derivative.norm() == norm
        if eigen == -one:
            pi = 1-y
            assert derivative == -5 + 6*pi - 2*pi*pi and t.residue() == 4
    for u, entries in [(r, {2, 3}), (1+r, {1, 4}), (-2*one, {0})]:
        assert {b.residue() for a, b, c, d in group
                if a+d == u and c.residue() == 0} == entries
    assert {2*c*c % 5 for c in range(1, 5)}.isdisjoint({1, 4})
    print("Only the scalar fold -I remains at writhe five.")


if __name__ == "__main__":
    main()
