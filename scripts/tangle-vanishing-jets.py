#!/usr/bin/env python3
"""Check the Laurent identity and example jets in notes/jones-vanishing-jets.md.

One nine-crossing state sum, then exact polynomial operations. No knot search.
"""

from fractions import Fraction as F
from math import ceil, factorial, gcd, lcm
from pathlib import Path
from runpy import run_path

bracket = run_path(str(Path(__file__).with_name("tangle-second-order.py")))
add, mul, delta = (bracket[key] for key in ("add", "mul", "DELTA"))
join, shift, reciprocal = (bracket[key] for key in ("join", "shift", "reciprocal"))


def grid():
    # N,E,S,W clockwise at each grid vertex. At 8 start at NW.
    # Top row 0..3, bottom 4..7, central crossing 8.
    edges = [(4*i+2, 4*(i+4)) for i in range(4)]
    edges += [(4*i+1, 4*i+7) for i in (0, 2, 4, 5, 6)]
    edges += [(18, 22), (26, 30), (0, 12), (4, 32), (8, 33), (11, 34), (5, 35)]
    assert sorted([i for pair in edges for i in pair]+[3, 13, 19, 29]) == list(range(36))

    def resolve(mask):
        components = list(range(36))

        def link(i, j):
            left, right = components[i], components[j]
            for k, c in enumerate(components):
                if c == right:
                    components[k] = left

        for i, j in edges:
            link(i, j)
        for i in range(9):
            b = 4*i
            if ((mask >> i) & 1) == i % 2:
                link(b, b+1)
                link(b+2, b+3)
            else:
                link(b, b+3)
                link(b+1, b+2)
        index = int(components[3] != components[13])
        assert components[3] == components[19 if index else 13]
        val = {9-2*mask.bit_count(): 1}
        for _ in range(len(set(components))-2):
            val = mul(val, delta)
        return index, val

    out = [{}, {}]
    for mask in range(1 << 9):
        index, value = resolve(mask)
        out[index] = add(out[index], value)
    return tuple(out)


def beta(x):
    return add(x[0], mul(delta, x[1]))


# In z = -A^4, constant coefficient first.
P = {i: c for i, c in enumerate((1, 1, 1, 0, -1, -2, -2, -2, -1, 0, 1, 2, 1, 1)) if c}


def check_family():
    x = shift(grid(), -4)
    y = shift(join(reciprocal(-2), reciprocal(3))[::-1], -6)
    w = join(x, y)
    assert beta(x) == {-9: -1} and beta(y) == {-15: -1}
    assert beta(w) == {-24: 1}
    assert x[0] == {15: -1, -9: -1, 3: -1, -1: 1, -13: 1}
    assert y[0] == {13: -1, 1: -1, -3: 1}
    assert bracket["measure"](x, y[::-1]) == (1, -288)
    assert all(i % 4 == 0 for i in w[0])
    a = {i//4+6: (-c if i % 8 else c) for i, c in w[0].items()}
    assert mul(P, {2: 1, 1: -2, 0: 1}) == mul(
        {2: 1, 1: -1, 0: 1}, add({0: 1}, mul({0: -1}, a)))
    assert sum(P.values()) == sum((-1)**i*c for i, c in P.items()) == 0
    assert sum(i*c for i, c in P.items()) == 12
    assert sum((-1)**i*i*c for i, c in P.items()) == -12
    print("Confirmed the two denominator brackets and the exact filling polynomial.")
    for n in (-3, -2, 0, 1, 4):
        # Compare *whole* brackets after dividing out the two monomials.
        u = reciprocal(n)
        den = add(mul(delta, u[0]), u[1])
        assert len(den) == 1
        (i, c), = den.items()
        assert abs(c) == 1
        v = join(w, u)
        raw = mul({24-i: c}, add(mul(delta, v[0]), v[1]))
        assert all(i % 4 == 0 for i in raw)
        zterms = {i//4: (-c if i % 8 else c) for i, c in raw.items()}
        assert zterms == add({0: 1}, mul(P, add({n: 1}, {0: -1})))
        assert bracket["measure"](w, u) == (1, -24*n)
    print("Checked the full Laurent quotients for five fillings.")


def log_coefficients(n, order):
    # Taylor coefficients of V(-exp(-h)), then its formal logarithm via V' = V log(V)'.
    v = mul({-24*(n % 2): 1}, add({0: 1}, mul(P, add({n: 1}, {0: -1}))))
    assert sum(v.values()) == 1
    terms = [F(sum(i**j*c for i, c in v.items()), factorial(j)) for j in range(order+1)]
    logs = [F(0)]
    for j in range(1, order+1):
        logs.append(terms[j] - sum((i*logs[i]*terms[j-i] for i in range(1, j)), F(0))/j)
    return logs


def check_examples():
    # A signed n specifies a filling. A negative multiplicity is never used.
    for n in (-2, 1, 2):
        print(f"n={n}: log coefficients", *log_coefficients(n, 6)[1:])
    for n in (-10, 10):
        # K_n # K_-n removes the h² term, leaving a nonzero h³ term.
        x, y = log_coefficients(n, 4), log_coefficients(-n, 4)
        assert x[1]+y[1] == x[2]+y[2] == 0
        assert x[3]+y[3] == 12*n*n
        # K_(2n) # K_(-n) # K_(-n), then take the sum with its mirror.
        v = log_coefficients(2*n, 4)
        assert v[2]+2*y[2] == 0
        assert 2*(v[4]+2*y[4]) == 24*n*n*(n+9)
        print(f"n={n}: mirrored triple, order four =", 2*(v[4]+2*y[4]))


def log_polynomials(order):
    """Coefficients of h^j in log G_n as polynomials in n, for even n."""
    moments = [F(sum(i**j*c for i, c in P.items()), factorial(j))
               for j in range(order+1)]
    v = [{}] + [{d: moments[j-d]/factorial(d) for d in range(1, j)}
                for j in range(1, order+1)]
    logs = [{}]
    for j in range(1, order+1):
        logs.append(add(v[j], *(mul({0: F(-i, j)}, mul(logs[i], v[j-i]))
                                for i in range(1, j))))
        if j >= 2:
            assert max(logs[j]) == j-1 and logs[j][j-1] == F(12, factorial(j-1))
    return logs


def vector(word, order):
    # Keys are (filling integer, mirror sign), values are nonnegative weights.
    out = [F(0)]*(order+1)
    for (n, sign), weight in word.items():
        assert weight > 0
        for j, c in enumerate(log_coefficients(n, order)):
            out[j] += weight*sign**j*c
    return out


def combine(word, other, scale):
    for k, c in other.items():
        word[k] = word.get(k, F(0)) + scale*c


def certificates(order):
    """Construct two positive sums at each order, with no parameter scan."""
    polys = log_polynomials(order)
    directions = {}
    for r in range(1, order+1):
        # Bound all lower-order correction costs in units of |n|^(r-2).
        if r >= 2:
            errors = [sum(map(abs, p.values()), F(0)) for p in polys[:r+1]]
            lead = polys[r][r-1]
            errors[r] -= lead
            for i in range(1, r):
                for j in range(i+1, r+1):
                    errors[j] += errors[i]*max(abs(directions[i, s][1][j]) for s in (-1, 1))
            magnitude = 2*(1 + ceil(errors[r]/(2*lead)))
        for sign in (-1, 1):
            if r == 1:
                word = {(1, -sign): F(1)}
            elif r % 2:
                word = {(magnitude, sign): F(1)}
            else:
                word = {(sign*magnitude, 1): F(1)}
            for i in range(1, r):
                c = vector(word, i)[i]
                if c:
                    combine(word, directions[i, -1 if c > 0 else 1][0], abs(c))
            v = vector(word, order)
            assert all(x == 0 for x in v[:r]) and sign*v[r] > 0
            unit = {k: c/abs(v[r]) for k, c in word.items()}
            directions[r, sign] = unit, vector(unit, order)
            scale = lcm(*(c.denominator for c in unit.values()))
            counts = {k: int(c*scale) for k, c in unit.items()}
            common = gcd(*counts.values())
            counts = {k: c//common for k, c in counts.items()}
            verified = vector(counts, r)
            assert all(x == 0 for x in verified[:r]) and sign*verified[r] > 0
            yield r, sign, counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_family()
    check_examples()
    for r, sign, counts in certificates(6):
        print(f"Order {r}, sign {sign:+}: {len(counts)} types, "
              f"largest filling uses {max(abs(n).bit_length() for n, _ in counts)} bits")
