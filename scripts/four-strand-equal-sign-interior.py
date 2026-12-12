"""Arithmetic checks for notes/four-strand-equal-sign-interior.md.

Only the short intervals need continued fractions of bounded length.
For each of six unbounded families, three evaluations in the twist
parameter determine the whole Laurent identity.
"""
from math import isqrt
from pathlib import Path
from runpy import run_path

pieces = run_path(str(Path(__file__).with_name("four-strand-equal-sign.py")))["pieces"]
shared = run_path(str(Path(__file__).with_name("four-strand-shared-crossing.py")))
arc, sub, signed = (shared[name] for name in ("arc", "sub", "signed"))
add, mul, trace = (arc[name] for name in ("add", "mul", "burau_trace"))
Z = "ababab"
WRITHES = (-5, -3, -1, 1, 3, 5)
GOOD = {(3, 1, 7), (3, 3, 5), (5, 3, 3), (7, 1, 3)}


def sign(w):
    return (-1)**(((w+1)//2) % 2)


def correction(w):
    return {-3: -8, 5: 8}.get(w, 0)


def blocks(length):
    for u in range(length-1):
        for m in range((5-u)//3, (1+length-u)//3+1):
            assert 3*m+u-length < 2 < 3*m+u
            for word, a, _, q, d in pieces(u, length-u):
                yield word, m, a, q, d, (-1)**(m % 2), 6*m+2*u-length


def check_short():
    pairs = surviving = 0
    families = set()
    for q, w, t in GOOD:
        for j in (1, 2):
            # Also include cyclic exchange and reversal.
            g, h = "B"*q, "B"*(j+t-2)+"a"*(j-1)+"B"
            for left, right, i, k in ((g, h, -1, -2), (h, g, -2, -1)):
                families.add((left, right, i, k, w))
                families.add((left[::-1], right[::-1], k, i, w))
    for n in range(3, 8):
        for length in range(3, 11-n):
            for g, m, a, q, d, eps, e in blocks(n):
                for h, z, A, Q, D, s, f in blocks(length):
                    pairs += 1
                    for w in WRITHES:
                        total = w-2-e-f
                        left = (q+eps*(4-e)-a-d)*(Q+s)+(Q+s*(4-f)-A-D)*(q+eps)
                        if left != (total+3)*(q+eps)*(Q+s)+correction(w)*eps*s:
                            continue
                        # Solve for i,k with given sum by the discriminant.
                        p = q*Q
                        x = (1+2*total)*p+2*(a*Q+D*q)
                        y = p+2*(d*Q+A*q)
                        target = (p+2*(eps*Q+s*q))**2-2*eps*s*sign(w)*p
                        disc = (x+y)**2-4*target
                        if disc < 0 or isqrt(disc)**2 != disc:
                            continue
                        for diff in {isqrt(disc), -isqrt(disc)}:
                            i, rem = divmod(x-y+diff, 4*p)
                            if rem:
                                continue
                            surviving += 1
                            assert m == z == 1 and (g, h, i, total-i, w) in families
    assert (pairs, surviving) == (464, 16)
    print(f"{pairs} short pairs, {surviving} survivors in the stated families")


def check_divisors():
    remaining = set()
    for original in WRITHES:
        for w, delta in ((original, correction(original)), (14-original, -correction(original))):
            for q in range(3, 34, 2):
                if delta % (q-1):
                    continue
                for s in (-1, 1):
                    t = s*(q+w-11-delta//(q-1))
                    H, rem = divmod((q-2)*t-sign(w)*s, 2*q)
                    if rem or H <= 0:
                        continue
                    for a in range(H):
                        if (a*(a+t+2*s)+1) % H == 0:
                            remaining.add((q, w, s, t, H, a))
    expected = {(q, w, -1, t, 1, 0) for q, w, t in GOOD}
    expected.update({(3, -3, -1, 7, 1, 0), (3, 5, -1, 7, 1, 0),
                     (3, 9, 1, 5, 1, 0), (3, 13, 1, 5, 1, 0),
                     (3, 17, 1, 5, 1, 0), (3, 15, 1, 7, 1, 0),
                     (21, 1, 1, 11, 5, 1), (23, -1, 1, 11, 5, 1),
                     (9, 15, 1, 13, 5, 2), (9, 15, 1, 13, 5, 3)})
    assert remaining == expected
    print(f"{len(remaining)} divisor and residue rows")


def defect(word, w):
    letters = signed(word)
    assert sum(1 if i > 0 else -1 for i in letters) == w
    r = {1: 1, -1: 1}
    standard = trace(letters)
    folded = sub(trace([i//3 if abs(i) == 3 else i for i in letters]), {0: 1})
    lhs = add(sub(mul(r, r), add(r, {0: 1})), mul(sub({0: 1}, r), standard), folded)
    j = -(w+1)//2
    return sub(lhs, {j: sign(w), j+1: -sign(w)})


def residual(q, w, t, a, n):
    g = Z+"B"*q
    if a == 0:
        h = Z*4+"B"*(n+t+2)+"a"*(n-1)+"B"
    else:
        middle = {1: "aBBBB", 2: "aaBB", 3: "aBaB"}[a]
        h = Z*4+"B"*(n+(2 if a == 1 else 3))+middle+"a"*(n-1)+"B"
    if w > 5:
        g, h = ("a"+Z+v.swapcase()+"a" for v in (g, h))
        return defect(g+"AAc"+h+"Ac", 14-w)
    return defect(g+"Ac"+h+"AAc", w)


def check_interpolation():
    for row in ((21, 1, 11, 1), (23, -1, 11, 1), (9, 15, 13, 2),
                (9, 15, 13, 3), (3, 17, 5, 0), (3, 15, 7, 0)):
        a, b, c = [residual(*row, n) for n in (1, 2, 3)]
        assert a == b == c and a
        print(row, "constant nonzero defect with lowest term", (min(a), a[min(a)]))


if __name__ == "__main__":
    check_short()
    check_divisors()
    check_interpolation()
