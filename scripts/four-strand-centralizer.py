#!/usr/bin/env python3
"""Check the small-span boundary of notes/four-strand-centralizer.md."""

from itertools import product
from pathlib import Path
import runpy

transfer = runpy.run_path(str(Path(__file__).with_name("four-strand-outer-transfers.py")))
burau, trace = transfer["burau"], transfer["trace"]
L = "ac"
K = L + "b"
delta = K * 2


def power(word, k):
    return word * k if k >= 0 else transfer["inv"](word) * (-k)


def braid(ns, e, h, k):
    return (power("a", h) + power("c", k) + power(delta, e)
            + K + "".join(power(L, n) + K for n in ns))


def stats(ns, e, p):
    r = len(ns)+1
    powers = ns + (p,)
    changes = sum(a*b < 0 for a, b in zip(powers, powers[1:] + powers[:1]))
    a = sum(map(abs, ns))
    d = 2*a + abs(p) - r + changes
    w = 2*sum(ns) + 3*(r+2*e) + p
    lead = (-1)**((e + sum(n > 0 for n in powers)) % 2)
    return w, d, lead


def internal(length, excess):
    if length == 0:
        yield ()
        return
    for extra in range(excess+1):
        for rest in internal(length-1, excess-extra):
            for sign in (-1, 1):
                yield (sign*(1+extra),) + rest


def small():
    for r in range(1, 6):
        for p in range(2, 8-r):
            for ns in internal(r-1, (7-r-p)//2):
                if ns > ns[::-1]:
                    continue
                base, d, _ = stats(ns, 0, p)
                if d > 5:
                    continue
                for w in (-3, -1, 1, 3):
                    if (w-base) % 6:
                        continue
                    e = (w-base)//6
                    R = r+2*e
                    bound = max(1, 4-R-sum(max(0, n) for n in ns))
                    for h in range((p+1)//2, bound+1):
                        yield ns, e, h, p-h


def check_plane(ns, e):
    """Recover the diagonal entries from the full three-dimensional action."""
    add, shift, times = (transfer[k] for k in ("add", "shift", "times"))
    den = {0: 1, 1: -1}
    matrix = burau(braid(ns, e, 0, 0), 3)
    x, y, z = [add(row[0], shift(row[2], 1, -1)) for row in matrix]
    # 2(1-y) times each entry in (8).
    entries = [add(times(den, add(x, shift(z, -1, -1))), shift(y, 0, -2)),
               shift(add(y, times(den, matrix[1][1])), 0, 2)]
    r = len(ns)+1
    hi = r+2*e+sum(max(0, n) for n in ns)
    lo = r+2*e+sum(min(0, n) for n in ns)
    first = (-1)**((e+sum(n > 0 for n in ns)) % 2)
    starts = [n for i, n in enumerate(ns) if i == 0 or n*ns[i-1] < 0]
    u, v = -first * 2**sum(n < 0 for n in starts), first * 2**sum(n > 0 for n in starts)
    for i, a in enumerate(entries):
        assert (min(a), max(a)) == (lo, hi+1)
        assert a[hi+1] == -2*(u, v)[i] and a[lo] == 2*(v, u)[i]
        path = [i] + [int(n > 0) for n in ns] + [i]
        switches = sum(x != y for x, y in zip(path, path[1:]))
        twice = 4*r - 2*switches
        for j, n in enumerate(ns, 1):
            if abs(n) == 1:
                d = (path[j-1] != path[j]) + (path[j+1] != path[j])
                twice += (-4, -2, -1)[d]
        assert 2*a.get(lo+1, 0) == (twice-2)*a[lo]
    if all(n > 0 for n in ns):
        b = 1+sum(n > 1 for n in ns)
        assert entries[0].get(hi, 0) == (2*b-1)*entries[0][hi+1]


def test(params):
    ns, e, h, k = params
    w, d, sign = stats(ns, e, h+k)
    word = braid(*params)
    f = burau(word, 2)
    u = trace(f)
    assert (max(u), min(u)) == ((w+d)//2, (w-d)//2), params
    assert u[max(u)] == u[min(u)] == sign, params
    check_plane(ns, e)
    values = transfer["polynomial_test"](word, f, w)
    return values == "all" or 0 in values


def check_single_crossing():
    # Test the reductions in four-strand-centralizer-defects.md on fixed
    # lengths. All words in the first table have the same outer factors.
    for j in (1, 2, 4):
        examples = [((1,)+(-1,)*(j-1)+(-2,)+(1,)*(j-1)+(2,), -1-j, "b")]
        if j == 1:
            examples.append(((1, -1, 3), -3, "B"))
        else:
            examples.append(((1,)+(-1,)*j+(2,)+(1,)*(j-2)+(2,), -2-j, "B"))
        for ns, e, middle in examples:
            y = "b"*j + "CA" + middle + L + "B"*(j-1)
            reduced = "Bac" + y + "acBCA"
            assert burau(braid(ns, e, 0, 0), 3) == burau(reduced, 3)
            assert transfer["analyze"]("a"+reduced)["Jones one"] == [0, 1]
    # Each expression for the integral fold is quadratic in j after fixing
    # an end length and w. Three values check the polynomial identity.
    for w in (-3, -1, 1, 3):
        for j in (1, 2, 3):
            for l, k in [(2, j+6-w), (j+6-w, 2)]:
                ns = (1, 2)+(1,)*(l-2)+(-1,)*j+(1,)*(k-1)+(2,)
                word = braid(ns, -l-k, 0, 0)
                reduced = "BBac"+"B"*(l-2)+L+"b"*(j+1)+L+"B"*(k-1)+"acBCA"
                assert burau(word, 3) == burau(reduced, 3)
                (a, _), (c, d) = [[sum(p.values()) for p in row] for row in burau(word, 2)]
                assert 7*(2-a-c-d)+c == -12*j*j-(3-w)*(12*j+8)


if __name__ == "__main__":
    cases = list(small())
    assert len(cases) == 62
    survivors = [params for params in cases if test(params)]
    assert survivors == [
        ((), -1, 2, 0), ((), -1, 2, 2), ((), -2, 4, 2),
        ((-1,), -1, 2, 1), ((1, 1), -2, 2, 0),
        ((1, 1, 1), -3, 3, 0), ((1, 1, 1, 1), -4, 2, 0)]
    # Longer mixed examples of the extreme and next-coefficient formulas.
    for ns in [(1, 1, -1, 1), (2, -2, 1, 3, 1, -1), (-1, -1, 2, 1)]:
        test((ns, -2, 2, 1))
    check_single_crossing()
    print("Checked block expansions, 62 boundary cases and mixed-list reductions.")
