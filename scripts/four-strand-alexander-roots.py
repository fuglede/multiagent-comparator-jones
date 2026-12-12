#!/usr/bin/env python3
"""Certify the bounds in notes/four-strand-alexander-roots.md.

Optionally test a single writhe-five fold, e.g.
    python3 scripts/four-strand-alexander-roots.py 3 1 4 1 5 1 7
Arguments are the center exponent followed by positive alternating run lengths.
No external packages or floating-point arithmetic are needed.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q


def delta(x):
    return x**6 - 4*x**4 + 1


def refine(interval):
    a, b = interval
    mid = (a + b)/2
    return (a, mid) if delta(a)*delta(mid) < 0 else (mid, b)


def isolate(a, b):
    interval = Q(a), Q(b)
    assert delta(interval[0])*delta(interval[1]) < 0
    for _ in range(40):
        interval = refine(interval)
    return interval


FIRST = isolate(".73307", ".73308")
SECOND = isolate("1.98379", "1.98380")

# Low-degree first in Z[v]/(v^6 - 4v^4 + 1).
ZERO = (0,)*6
ONE = (1, 0, 0, 0, 0, 0)
BOUND = (-6, 3, 2, 11, 0, -3)


def v(p):
    return (-p[5], p[0], p[1], p[2], p[3] + 4*p[5], p[4])


def add(*terms):
    return tuple(map(sum, zip(*terms)))


def scale(k, p):
    return tuple(k*a for a in p)


def sub(p, q):
    return add(p, scale(-1, q))


def bounds(p, interval):
    a, b = interval
    # Positive arguments. Evaluate positive and negative terms separately.
    lo = sum(c*(a if c > 0 else b)**j for j, c in enumerate(p))
    hi = sum(c*(b if c > 0 else a)**j for j, c in enumerate(p))
    return lo, hi


def sign(p, interval):
    if p == ZERO:
        return 0
    # Irreducibility ensures that a nonzero remainder cannot vanish.
    while True:
        lo, hi = bounds(p, interval)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        interval = refine(interval)


def certify():
    # Twice sin(5 theta/2) and the numerator of Y before subtracting X.
    sine = (0, 5, 0, -5, 0, 1)
    temp = sub(scale(4, sine), v(v(sine)))
    twice_a = sub(add(temp, scale(2, v(v(temp)))), v(v(v(v(temp)))))
    assert twice_a == scale(2, add(BOUND, (6, 0, -2, 0, 0, 0)))
    for root, lower in [(FIRST, ".972417"), (SECOND, "1.527416")]:
        lo, hi = bounds(BOUND, root)
        assert Q(lower) < lo <= hi < Q(lower) + Q("0.000001")
        assert bounds(sine, root)[0] > 0

    # rho > .983, sigma < .017. Only the two extreme slopes matter.
    assert SECOND[0]**2 - 3 > Q(".966")**2
    # C = 2 cos(n alpha), S = sin(n alpha) / sin(alpha).
    c0, c = scale(2, ONE), v(ONE)
    s0, s = ZERO, ONE
    for n in range(1, 45):
        if n <= 20 or n >= 26:
            expected = 1 if n <= 20 else -1
            assert sign(s, SECOND) == expected
            assert sign(add(scale(50, c), scale(19, s)), SECOND) == expected
            assert sign(sub(scale(2, s), c), SECOND) == expected
        if n == 21:
            # Twice the trace of the product for runs 1 and 21.
            trace = add(v(c), sub(v(v(s)), scale(2, s)))
            lo, hi = bounds(trace, SECOND)
            assert -4 < lo <= hi < 4
        c0, c = c, sub(v(c), c0)
        s0, s = s, sub(v(s), s0)
    # Minimum denominator and F_{-.19}(2), F_1(-.4), respectively.
    rho, sigma = Q(".983"), Q(".017")
    assert rho - Q(".4") > 0
    assert (-Q(".19") - 2*sigma)/(rho - Q(".38")) > -Q(".4")
    assert (1 + Q(".4")*sigma)/(rho - Q(".4")) < 2


def folded_trace(m, runs):
    """X in the quotient ring, using coefficients of I, A, B and AB."""
    a, b, c, d = ONE, ZERO, ZERO, ZERO
    for p, q in zip(runs[::2], runs[1::2]):
        for _ in range(p):
            a, b, c, d = (
                scale(-1, add(b, c, v(d))),
                sub(add(a, v(b), v(c), v(v(d))), d),
                add(v(c), d),
                scale(-1, c),
            )
        for _ in range(q):
            a, b, c, d = scale(-1, c), scale(-1, d), add(a, v(c)), add(b, v(d))
    trace = sub(add(scale(2, a), v(b), v(c), v(v(d))), d)
    return scale((-1)**(m+1), trace)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fold", nargs="*", type=int, metavar="N")
    args = parser.parse_args()
    if not __debug__:
        parser.error("checks require Python assertions")
    certify()
    print("Verified both root bounds and the cone for lengths 1–20 and 26–44.")
    if not args.fold:
        return
    m, *runs = args.fold
    if not runs or len(runs) % 2 or min(runs) < 1:
        parser.error("expected a center exponent and pairs of positive run lengths")
    if 6*m + sum(runs[::2]) - sum(runs[1::2]) != 5:
        parser.error("the fold must have writhe five")
    x = folded_trace(m, runs)
    print("X coefficients modulo Delta, constant term first:", x)
    for i, root, required in [(1, FIRST, 1), (2, SECOND, -1)]:
        actual = sign(sub(x, BOUND), root)
        print(f"Root {i}:", "passes" if actual == required else "excluded")


if __name__ == "__main__":
    main()
