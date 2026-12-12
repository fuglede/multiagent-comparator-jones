"""Short-column calculation for notes/four-strand-twist-splits.md."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("four-strand-exchange.py")))
diagonal = lib["diagonal"]
matrix = run_path(str(Path(__file__).with_name("four-strand-equal-sign-exterior.py")))["matrix"]


def lift(lam, eta):
    if abs(lam) != 1:
        yield from lib["lifts"](lam, eta)
        return
    m, rem = divmod(eta+3*lam+3, 6*lam)
    if not rem and (-1)**(m % 2) == -lam:
        yield (1,), m


def cubic(e, x):
    return x**3-e*x*x-(1-e)*x


def cases():
    for e in (0, 2):
        for lam in range(-8, 9):
            if not cubic(e, lam):
                continue
            for gap in lib["divisors"](cubic(e, lam)):
                mu = lam+gap
                if abs(mu) < abs(lam):
                    continue
                square = (e-1)*lam*mu
                if square < 0 or isqrt(square)**2 != square:
                    continue
                assert cubic(e, mu) % gap == 0
                for g in lift(lam, cubic(e, lam)//gap):
                    for h in lift(mu, -cubic(e, mu)//gap):
                        yield e, lam, mu, g, h


def test(e, g, h):
    y = Fraction(2)
    d, r = 1-y, y+1/y
    first = (r-1)*y**(e+2)*diagonal(g, 1/y)*diagonal(h, 1/y)
    second = (r*d-diagonal(g, y))*(r*d-diagonal(h, y))
    return first-second == (r-1)*d*d*(1 if e == 0 else -1/y)


def word(piece):
    return "".join(("a" if i % 2 else "B")*r for i, r in enumerate(piece[0]))


def powers(e, g, h):
    x, y = word(g), word(h)
    a, b, q, d = matrix(x)
    A, B, Q, D = matrix(y)
    total = e-6*(g[1]+h[1])+x.count("B")+y.count("B")-x.count("a")-y.count("a")
    target = (3-e)*(-1)**((g[1]+h[1]) % 2)
    # tr(G a^i H a^(total-i)) - target = u+vi-qQ i^2.
    u = a*A+b*Q+q*B+d*D+total*(q*A+d*Q)-target
    v = a*Q+q*D-q*A-d*Q+total*q*Q
    disc = v*v+4*u*q*Q
    if disc < 0 or isqrt(disc)**2 != disc:
        return
    for root in {isqrt(disc), -isqrt(disc)}:
        i, rem = divmod(v+root, 2*q*Q)
        if not rem:
            yield i, total-i


def main():
    pairs = traces = 0
    survivors = set()
    for e, lam, mu, g, h in cases():
        pairs += 1
        if test(e, g, h):
            traces += 1
            for i, k in powers(e, g, h):
                survivors.add((e, lam, mu, word(g), g[1], word(h), h[1], i, k))
    assert pairs == traces == 18
    assert survivors == {(0, s, -s, x, int(s > 0), x[::-1], int(s < 0), -1, -1)
                         for s in (-5, 5) for x in ("BBaB", "BaBB")}
    assert test(2, ((1,), 1), ((1,), 1))
    print("18 short pairs, four orientations of the exchange family")


if __name__ == "__main__":
    main()
