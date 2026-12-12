"""Cyclic Laurent arithmetic for notes/four-strand-power-quotient.md.

The only finite table is for writhe five. The factorization check for the
two other writhes keeps the last exponent as an independent variable.
"""
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("four-strand-equal-sign-interior.py")))
add, sub, mul = lib["add"], lib["sub"], lib["mul"]


def shift(p, k):
    return mul(p, {k: 1})


def coefficients(w):
    rho = {1: 1, -1: 1}
    H = sub({0: 1}, rho)
    j = -(w+1)//2
    T = {j: lib["sign"](w), j+1: -lib["sign"](w)}
    a = mul(rho, H)
    b = add(sub(a, shift(mul(rho, add({0: 1}, mul(H, H))), w)),
            mul(T, add({0: 1}, shift(H, 2*w))))
    c = add(sub(mul(rho, add({0: 1}, mul(H, H))), shift(a, w)),
            mul(T, add(H, {2*w: 1})))
    assert c == {w-k: -v for k, v in b.items()}
    return a, b, c


def vanishes(a, b, c, m, n):
    f = sub(add(shift(a, 2*n), shift(c, n), b), shift(a, 5-n))
    cyclic = [0]*m
    for degree, value in f.items():
        cyclic[degree % m] += value
    return not any(cyclic)


def main():
    for w in (1, 3):
        a, b, c = coefficients(w)
        assert c == mul(a, add({1: -2}, {w-2: -1}))
        assert b == mul(a, add({2: 1}, {w-1: 2}))
    a, b, c = coefficients(5)
    assert (len(a), min(a), max(a)) == (5, -2, 2)
    assert (len(b), min(b), max(b)) == (11, -3, 9)
    assert (len(c), min(c), max(c)) == (11, -4, 8)
    rows = [(m, n) for m in range(2, 53) for n in range(m) if vanishes(a, b, c, m, n)]
    assert rows == [(2, 1), (3, 2), (4, 1), (4, 3), (6, 5)]
    # No exact Laurent identity at any n, by the empty m=7 row.
    print("Writhe five residues", rows)


if __name__ == "__main__":
    main()
