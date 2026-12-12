"""Short corrected spans for notes/four-strand-two-crossings.md."""
from collections import defaultdict
from math import isqrt
from pathlib import Path
from runpy import run_path
from typing import NamedTuple

lib = run_path(str(Path(__file__).with_name("four-strand-equal-sign-interior.py")))
Z, power = lib["Z"], lib["shared"]["power"]


class Piece(NamedTuple):
    word: str
    m: int
    eps: int
    writhe: int
    ends: int
    interior: bool
    a: int
    q: int
    d: int
    value: int  # G(1)
    slope: int  # 2G'(1)


def pieces(limit):
    for n in range(3, limit+3):
        for v in range(n-1):
            centers = []
            # u = 3m+v, n-limit <= u <= 4+limit, including endpoint losses.
            for m in range((n-limit-v+2)//3, (4+limit-v)//3+1):
                u = 3*m+v
                low = u-n
                eps = (-1)**(m % 2)
                lo, hi = min(low, 2), max(u, 2)
                if eps == -1:
                    if low == 2:
                        lo += 2 if v == 0 else 1
                    if u == 2:
                        hi -= 2 if n-v == 2 else 1
                width = hi-lo
                if width <= limit:
                    assert width >= 3
                    centers.append((width, m, eps, low+u, hi+lo, low < 2 < u))
            if not centers:
                continue
            for word, a, _, q, d in lib["pieces"](v, n-v):
                assert q >= 3
                for width, m, eps, e, ends, interior in centers:
                    yield width, Piece(word, m, eps, e, ends, interior, a, q, d,
                                       eps*q+1, eps*((e+1)*q-a-d)+4)


def candidates(groups):
    for j in range(3, 9):
        for k in range(j, 17-j):
            for g in groups[j]:
                for h in groups[k]:
                    if g.interior and h.interior:
                        continue
                    deriv = g.slope*h.value+h.slope*g.value
                    value = g.value*h.value
                    for w in lib["WRITHES"]:
                        if deriv != (w+1)*value+lib["correction"](w):
                            continue
                        if j+k > 12 and g.ends+h.ends != w+1:
                            continue
                        yield g, h, w


def powers(g, h, w):
    # The scaled factors of (11) are x-2pi and y+2pi with p = qQ.
    total = w-2-g.writhe-h.writhe
    p = g.q*h.q
    x = (1+2*total)*p+2*(g.a*h.q+h.d*g.q)
    y = p+2*(g.d*h.q+h.a*g.q)
    target = (p+2*(g.eps*h.q+h.eps*g.q))**2-2*g.eps*h.eps*lib["sign"](w)*p
    disc = (x+y)**2-4*target
    if disc < 0 or isqrt(disc)**2 != disc:
        return
    for diff in {isqrt(disc), -isqrt(disc)}:
        i, rem = divmod(x-y+diff, 4*p)
        if not rem:
            yield i, total-i


def canonical(m, g, i, n, h, k, w):
    return min((m, g, i, n, h, k, w), (n, h, k, m, g, i, w),
               (m, g[::-1], k, n, h[::-1], i, w), (n, h[::-1], i, m, g[::-1], k, w))


def expected():
    for n in range(1, 5):
        yield canonical(0, "BBB", 0, 0, "B"*n+"a"*(n+2)+"B", -1, -1)
    for n in range(5):
        yield canonical(0, "BBB", 0, 1, "B"*(n+2)+"a"*n+"B", -1, 1)
    for w in (1, 3):
        for r in (range(2, 7) if w == 1 else range(1, 6)):
            yield canonical(0, "Ba"+"B"*r, -1, 1, "B"+"a"*(r+w-3)+"BB", -1, w)


def main():
    groups = defaultdict(list)
    for width, g in pieces(13):
        groups[width].append(g)
    rows = tests = 0
    survivors = set()
    for g, h, w in candidates(groups):
        rows += 1
        for i, k in powers(g, h, w):
            tests += 1
            word = (power(Z, g.m)+g.word+power("a", i)+"c"
                    +power(Z, h.m)+h.word+power("a", k)+"c")
            if not lib["defect"](word, w):
                survivors.add(canonical(g.m, g.word, i, h.m, h.word, k, w))
    assert (rows, tests, len(survivors)) == (2313, 76, 19)
    assert survivors == set(expected())
    print(f"{rows} derivative rows, {tests} trace tests, {len(survivors)} classes")


if __name__ == "__main__":
    main()
