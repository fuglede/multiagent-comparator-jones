"""Taylor coefficients for notes/four-strand-cube-scalar.md.

At writhe three G = (F - target)/((1-y)(2-u)), u = y+1+y^(-1).
We use the original Laurent matrices and the integral basis 1,y over Z[u].
"""
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("four-strand-cube-classes.py")))
laurent = lib["laurent"]()
image, specialize, Z = (lib[k] for k in ("image", "specialize", "Z"))
divide = laurent["arc"]["divide"]
BASE = Z+"CBA"*4
U = {-1: 1, 0: 1, 1: 1}
DEN = {-1: -1, 0: 2, 1: -2, 2: 1}


def inverse(w):
    return w[::-1].swapcase()


def power(w, k):
    return w*k if k >= 0 else inverse(w)*(-k)


def conjugate(g, w):
    return g+w+inverse(g)


def comm(x, y):
    return conjugate(x, y)+inverse(y)


def coordinates(v):
    return v[:3]+(-sum(v[:3]),), v[3:]+(3-sum(v[3:]),)


FIXED, MOVING = [[conjugate(g, r) for g in ("", "ab", "b", "B")] for r in "ac"]


def lift(v):
    f, h = coordinates(v)
    return "".join(power(r, 3*k) for r, k in zip(FIXED+MOVING, f+h))+BASE


@cache
def coefficients(word):
    poly = divide(laurent["defect"](word, 3), DEN)
    result = []
    for _ in range(5):
        a, b = specialize(poly)
        result.append((a, b))
        poly = divide(laurent["sub"](poly, {0: a, 1: b}), U)
    assert result[:2] == [(0, 0)]*2
    return result


def samples(degree):
    for k in range(degree+1):
        for indices in combinations_with_replacement(range(6), k):
            yield tuple(indices.count(i) for i in range(6))


def invariant(v):
    cs = coefficients(lift(v))
    return cs[2][0]+4*cs[3][1]


def check_coordinates():
    assert len({image(r)[1] for r in FIXED}) == 4
    for x, y in zip(FIXED, MOVING):
        assert image(x)[1] == image(y)[1]
        assert lib["response"](image(x), image(BASE)) == (1, 2)
        assert lib["response"](image(y), image(BASE)) == (-1, 0)
    # The simplex through degree 2 determines the quadratic.
    for v in samples(2):
        f, h = coordinates(v)
        assert 2*coefficients(lift(v))[2][1] == sum(a*(2*b-a) for a, b in zip(f, h))
    # No pure cubes in the degree <= 3 polynomial invariant.
    for i in range(6):
        w = [invariant(tuple(n if j == i else 0 for j in range(6))) for n in range(4)]
        assert w[3]-3*w[2]+3*w[1]-w[0] == 0
    for n in range(4):
        assert invariant((0, 0, 0, n, n, n)) == -3*n*n+9*n-5


def check_changes():
    # The pair consists of the ordinary coefficient at q and the y coefficient at q+1.
    for v in samples(1):
        f, h = coordinates(v)
        d = [b-2*a for a, b in zip(f, h)]
        t = [b-a for a, b in zip(f, h)]
        word = lift(v)
        old = coefficients(word)

        def change(w, q):
            cs = coefficients(w+word)
            assert cs[:q] == old[:q] and cs[q][1] == old[q][1]
            return cs[q][0]-old[q][0], cs[q+1][1]-old[q+1][1]

        x, y = comm("aaa", "bbb"), comm("ccc", "bbb")
        for q in (2, 3):
            wd = x+inverse(y)
            assert change(conjugate("c", wd), q) == (-1, 1-d[1])
            if q == 2:
                assert change(x, q) == (0, t[2]-t[3])
                assert change(wd, q) == (0, d[2]-d[3])
            else:
                assert change(x, q) == (0, t[2]+t[3]-2*t[1])
                assert change(wd, q) == (2, 1-d[0]-d[1])
            x, y = comm("aaa", x), comm("ccc", y)


if __name__ == "__main__":
    check_coordinates()
    check_changes()
    print("Scalar class: norm identity, cubic congruence and six affine changes")
