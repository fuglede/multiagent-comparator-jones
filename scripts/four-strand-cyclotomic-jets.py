#!/usr/bin/env python3
"""Check the examples in notes/four-strand-cyclotomic-jets.md.

Use Laurent matrices in the original Burau basis and the four-strand
trace formula, independently of the singular change of basis in the note.
"""

from math import comb


def add(*polys):
    out = {}
    for p in polys:
        for i, c in p.items():
            out[i] = out.get(i, 0) + c
    return {i: c for i, c in out.items() if c}


def shift(p, k, scale=1):
    return {i+k: c*scale for i, c in p.items()}


def mul(p, q):
    return add(*(shift(p, i, c) for i, c in q.items()))


def trace(word, size):
    # Prepend crossings to the identity, changing exactly one row.
    rows = [[{0: 1} if i == j else {} for j in range(size)] for i in range(size)]
    for s in reversed(word):
        i = abs(s)-1
        if size == 2 and i == 2:
            i = 0

        def entry(j):
            left = rows[i-1][j] if i else {}
            right = rows[i+1][j] if i+1 < size else {}
            if s > 0:
                return add(shift(left, 1), shift(rows[i][j], 1, -1), right)
            return add(left, shift(rows[i][j], -1, -1), shift(right, -1))
        rows[i] = [entry(j) for j in range(size)]
    return add(*(rows[i][i] for i in range(size)))


def inv(word):
    return [-s for s in reversed(word)]


def comm(x, y):
    return x + y + inv(x) + inv(y)


def insertion(r, m, ell):
    assert r >= 1 and m % 2 == 0 and (6*ell) % m == 0
    a = [1, 2]*(6*ell)
    b = [3]*m
    w = a
    for _ in range(2 if r == 1 else r-1):
        w = comm(b, w)
    return w if r == 1 else comm(a, w)


def divisible(p, m, r):
    # Substitute t^m = 1 + x separately in each exponent class modulo m.
    # Shift to nonnegative exponents before taking Taylor coefficients.
    low = min(p)
    for j in range(r):
        out = {}
        for i, c in p.items():
            k, residue = divmod(i-low, m)
            out[residue] = out.get(residue, 0) + c*comb(k, j)
        if any(out.values()):
            return False
    return True


def check(r, m, ell, sign):
    c = insertion(r, m, ell)
    word = [1, 2, 3] + (c if sign == 1 else inv(c))
    perm = list(range(4))
    for s in word:
        i = abs(s)-1
        perm[i], perm[i+1] = perm[i+1], perm[i]
    assert perm == [1, 2, 3, 0]
    assert sum(1 if s > 0 else -1 for s in word) == 3
    assert trace(word, 2) == {}
    # (1+t)(V-1) = t(1+t+t²)(T+t) when w=3 and the folded trace vanishes.
    p = mul({1: 1, 2: 1, 3: 1}, add(trace(word, 3), {1: 1}))
    assert sum(c*(-1 if i % 2 else 1) for i, c in p.items()) == 0
    q = {}
    acc = 0
    for i in range(min(p), max(p)+1):
        acc = p.get(i, 0)-acc
        if acc:
            q[i] = acc
    assert acc == 0 and mul(q, {0: 1, 1: 1}) == p
    assert divisible(q, m, r)
    low = min(q)
    actual = sum(c*comb(i-low, r)*(-1 if (i-r) % 2 else 1) for i, c in q.items())
    if r == 1:
        expected = 24*ell*m*m
    else:
        expected = 72*ell**2*m**(r-1)*(1 if r % 2 == 0 else -3)
    assert actual == sign*expected, (r, actual, sign*expected)
    print(f"r={r}, M={m}, L={ell}, sign={sign:+}, leading coefficient {actual}")


def divide(p, divisor):
    """Exact Laurent division over the integers, with remainder required to vanish."""
    low, high = min(p), max(divisor)
    remainder = dict(p)
    quotient = {}
    for j in range(max(p)-high, low-1, -1):
        coeff, rem = divmod(remainder.get(j+high, 0), divisor[high])
        assert rem == 0
        if coeff:
            quotient[j] = coeff
            for i, c in divisor.items():
                remainder[i+j] = remainder.get(i+j, 0) - coeff*c
    assert not any(remainder.values())
    return quotient


def check_joint():
    # One balanced construction from notes/four-strand-finite-tests.md.
    psi = [-1]*3 + [-2]*2 + [-3, 2] + [3]*4 + [-2, 3, 2, 1, 2, 3, 3, 2, -1, -2, -3, -3]
    bigelow = comm([1, 2]*3, inv(psi)+[2]+psi)
    roots = comm([1, 2]*6, [3]*6)
    w = comm(bigelow, roots)
    for _ in range(2):
        w = comm(w, [1]+w+[-1])
    word = [1, 2, 3]+w
    assert len(word) == 4567
    assert trace(word, 2) == {}
    p = mul({1: 1, 2: 1, 3: 1}, add(trace(word, 3), {1: 1}))
    diff = divide(p, {0: 1, 1: 1})
    assert diff
    q = diff
    for _ in range(3):
        q = divide(q, {0: -1, 6: 1})
        q = divide(q, {0: 2, 1: -5, 2: 2})
    assert q
    print(f"Joint test: {len(word)} letters, nonzero V-1 supported on [{min(diff)}, {max(diff)}].")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for args in [(1, 2, 1), (2, 6, 1), (3, 4, 2), (4, 6, 1), (5, 2, 1)]:
        for direction in (1, -1):
            check(*args, direction)
    check_joint()
