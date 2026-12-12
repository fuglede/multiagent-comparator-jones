"""Exact certificate for the two-pair obstruction in four-strand-folded-signature.md."""

from fractions import Fraction as F
from functools import cache
from math import comb, isqrt
from pathlib import Path
from runpy import run_path

arc = run_path(str(Path(__file__).with_name("four-strand-unitary-arc.py")))
add, mul, evaluate = (arc[name] for name in ("add", "mul", "evaluate"))


def interpolate():
    """Recover P(v,x) as five polynomials in v. Its x-degree is at most four."""
    out = [{} for _ in range(5)]
    for i in range(-2, 3):
        basis = {0: 1}
        for j in range(-2, 3):
            if i != j:
                basis = mul(basis, {0: F(-j, i-j), 1: F(1, i-j)})
        for k, b in basis.items():
            out[k] = add(out[k], mul({0: b}, arc["discriminant"](5, i)))
    return out


POLY = interpolate()


def transform(p, a, b, degree):
    # (1+u)^degree p((a+b*u)/(1+u))
    assert all(0 <= i <= degree for i in p)
    linear = {0: a, 1: b}
    result = {}
    power = {0: 1}
    for i in range(degree+1):
        if i in p:
            rest = {k: comb(degree-i, k) for k in range(degree-i+1)}
            result = add(result, mul({0: p[i]}, power, rest))
        power = mul(power, linear)
    return [result.get(k, 0) for k in range(degree+1)]


def positive_box(lo, hi, upper):
    rows = [transform(p, lo, hi, 30) for p in POLY]
    for column in zip(*rows):
        assert min(transform(dict(enumerate(column)), -1, upper, 4)) > 0, (lo, hi, upper)


def certify_arcs():
    for d, start in ((7, 58), (13, 71)):
        for i in range(start, 82):
            lo, hi = F(i, 100), F(i+1, 100)
            g = 1/(4-hi**2)
            if d == 7:
                # k^2=(1-sin(7 theta/2))/2 increases here. Round k upwards.
                k2 = (1+arc["parabolic_x"](7, hi))/2
                k = F(isqrt(int(10**8*k2))+1, 10000)
                assert k*k >= k2 and g*(1+k) < 1
                upper = 1-2*(1-g*(1+k))**2
            else:
                # sin(13 theta/2) has no interior maximum here.
                top = max(-arc["parabolic_x"](13, v) for v in (lo, hi))
                upper = 1-(1-top)/(4-lo**2)
            positive_box(lo, hi, upper)
        print(f"imbalance {d}: {82-start} positive boxes")


@cache
def cosine(n, v):
    """cos(n lambda) where 2 cos(lambda) = -v."""
    if n < 0:
        return cosine(-n, v)
    if n == 0:
        return F(1)
    if n == 1:
        return -v/2
    return -v*cosine(n-1, v)-cosine(n-2, v)


def trace(d, p, q, r, s, v):
    g = 1/(4-v*v)
    h = 1-g

    def pair(a, b):
        return cosine(a-b, v)-cosine(a+b, v)

    sign = 1 if d == 7 else -1
    return sign*(g*cosine(d, v) + h*cosine(p+q+r+s, v)
                 - 2*g*h*pair(p, r)*pair(q, s))


def residuals(d):
    # For d=7 avoid N lambda/pi odd, for d=13 avoid a run times lambda/pi integral.
    if d == 7:
        allowed = {n for n in range(1, 54, 2)
                   if not any(n*238 <= 400*j <= n*253 for j in range(1, 54, 2))}
        runs = range(1, 1+(53-d)//2)
    else:
        runs = [n for n in range(1, 67)
                if not any(n*247 <= 400*j <= n*253 for j in range(1, 67))]
    for p in runs:
        for r in [0, *runs]:
            if r > p or (d == 7 and 2*(p+r)+d not in allowed):
                continue
            total = p+r+d
            for q in (range(1, total+1) if d == 7 else runs):
                s = total-q
                if s < 0 or s > q or (s == 0) != (r == 0):
                    continue
                if d == 13 and s and s not in runs:
                    continue
                yield p, q, r, s


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all certificate checks execute")
    certify_arcs()
    for d in (7, 13):
        cases = list(residuals(d))
        print(f"imbalance {d}: {len(cases)} residual tuples")
        for i in (20, 16, 12, 24, 14, 18, 22, 8, 6, 28, 15):
            v = F(i, 20)
            assert v*v < 2
            coeffs = {j: evaluate(c, v) for j, c in enumerate(POLY)}
            cases = [a for a in cases if evaluate(coeffs, trace(d, *a, v)) <= 0]
            if not cases:
                break
        assert not cases, cases
        print("all excluded")


if __name__ == "__main__":
    main()
