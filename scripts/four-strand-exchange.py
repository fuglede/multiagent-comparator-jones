"""Small determinant certificate for notes/four-strand-exchange-detection.md.

The divisibility identity gives all central powers and partner determinants.
After the integer tests only 21 ordered pairs need evaluation at y = 2.
"""
from fractions import Fraction
from math import gcd, isqrt


def phi(w, u):
    if w == 1:
        return (u-1)**2*(u+1)
    if w == 3:
        return (u-1)**3
    assert w == 5
    return (u+1)*(u*u-6*u+1)


def divisors(n):
    assert n
    for i in range(1, isqrt(abs(n))+1):
        if n % i == 0:
            yield i
            yield -i
            if abs(n) != i*i:
                yield n//i
                yield -n//i


def runs(q, u):
    """Odd-length positive continued fraction of q/u."""
    result = []
    while u:
        result.append(q//u)
        q, u = u, q % u
    if len(result) % 2 == 0:
        result[-1:] = [result[-1]-1, 1]
    return tuple(result)


def lifts(lam, eta):
    q = abs(lam)
    for u in range(1, q):
        if gcd(q, u) != 1:
            continue
        ns = runs(q, u)
        a, b, c, d = 1, 0, 0, 1
        e = 0
        for i, n in enumerate(ns):
            if i % 2:
                e += n
                b, d = b+n*a, d+n*c
            else:
                e -= n
                a, c = a+n*b, c+n*d
        assert (a, c) == (u, q)
        # Z^m has sign -lam/q. Each extra Z contributes 6*lam to eta
        # when this sign is held fixed.
        sign = -lam//q
        m, rem = divmod(eta-(e*lam+sign*(a+d)-2-lam*lam), 6*lam)
        if rem == 0 and (-1)**(m % 2) == sign:
            yield ns, m


def pairs(q):
    for lam in (-q, q):
        for w in (1, 3, 5):
            n = phi(w, lam)
            for eta in divisors(n):
                mu = lam+n//eta
                if abs(mu) < q or mu % 2 == 0 or gcd(mu, lam) != 1:
                    continue
                other, rem = divmod(phi(w, mu), lam-mu)
                if rem:
                    continue
                for g in lifts(lam, eta):
                    for h in lifts(mu, other):
                        yield w, lam, mu, g, h


def diagonal(piece, y):
    ns, m = piece
    c, d = 0, 1
    for i, n in enumerate(ns):
        if i % 2:
            d += c*(1-y**n)/(1-y)
            c *= y**n
        else:
            c += d*(1-y**(-n))/(1-1/y)
            d *= y**(-n)
    return (-y**3)**m*(c+(1-y)*d)


def test(w, g, h):
    y = Fraction(2)
    d, r = 1-y, y+1/y
    p = r-1
    first = p*y**(w+2)*diagonal(g, 1/y)*diagonal(h, 1/y)
    second = (r*d-diagonal(g, y))*(r*d-diagonal(h, y))
    return first-second == p*d*(-y)**((1-w)//2)


def main():
    count = 0
    for q in (3, 5, 7):
        remaining = set()
        for w, lam, mu, g, h in pairs(q):
            count += 1
            if test(w, g, h):
                remaining.add((w, lam, mu, g, h))
        n = (q-1)//2
        expected = {(1, -q, q+2, (g, 0), (h, 1))
                    for g in ((n, 1, 1), (1, 1, n))
                    for h in ((2, n, 1), (1, n, 2))}
        assert remaining == expected
        print(f"q = {q}, {len(remaining)} pairs in the twist family")
    assert count == 21


if __name__ == "__main__":
    main()
