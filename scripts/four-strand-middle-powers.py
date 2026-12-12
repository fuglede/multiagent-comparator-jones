"""Small integer certificate for notes/four-strand-middle-powers.md.

P, Q are outer exponent sums, m, n are the two middle exponents.
The proof bounds these four integers outside two explicit families.
The product identity recovers all possible outer exponents by divisors.
"""
from collections import Counter
from math import isqrt


def divisors(z):
    assert z
    for d in range(1, isqrt(abs(z))+1):
        if z % d == 0:
            yield from {d, -d, z//d, -z//d}


def split_power(P, U):
    # p+r=P, 1+pr=U.
    disc = P*P-4*(U-1)
    if disc >= 0 and isqrt(disc)**2 == disc and (P+isqrt(disc)) % 2 == 0:
        yield (P-isqrt(disc))//2, (P+isqrt(disc))//2


def rows():
    for w in (1, 3, 5):
        sigma = (-1)**((w+1)//2)
        for m in range(-19, 20):
            if abs(m) < 2:
                continue
            for n in range(-abs(m), abs(m)+1):
                if not n:
                    continue
                M = m+n
                S = w-M
                for P in range(-19, 20):
                    Q = S-P
                    if P > Q or Q > 19 or P*Q == 0:
                        continue
                    R = M*S+P*Q+m*n-w*sigma
                    if abs(R) < abs(m*n*P*Q) or R % (m*n):
                        continue
                    if (M*P*Q-sigma) % (m*n):
                        continue
                    for U in divisors(R//(m*n)):
                        V = R//(m*n*U)
                        if m*n*((U-1)*Q+(V-1)*P) != M*P*Q-sigma:
                            continue
                        for p, r in split_power(P, U):
                            for u, v in split_power(Q, V):
                                if p*r*u*v:
                                    yield w, m, n, p, r, u, v


def main():
    counts = Counter()
    for w, m, n, p, r, u, v in rows():
        if abs(n) == 1 and n in (p, r, u, v):
            counts["single"] += 1
        else:
            assert w == m+n == 1
            assert p*r == u*v == -2 and p+r == -1 and u+v == 1
            counts["opposite"] += 1
    assert counts == {"single": 69, "opposite": 17}
    print("69 single crossing reductions, 17 opposite twist reductions")


if __name__ == "__main__":
    main()
