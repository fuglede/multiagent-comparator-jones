"""Generate all four-braid unknot classes at given writhe and folded trace.

The list may repeat conjugacy classes. Negative exponents denote inverse
letters. See notes/four-strand-unknot-classes.md for the completeness proof.
"""
from argparse import ArgumentParser
from math import gcd, isqrt

a, b, c = (("a", 1),), (("b", 1),), (("c", 1),)


def power(g, k):
    return ((g, k),) if k else ()


def inv(word):
    return tuple((g, -k) for g, k in reversed(word))


def mirror(word):
    return tuple((g, -k) for g, k in word)


def integral(word):
    x, y, z, t = 1, 0, 0, 1
    for g, k in word:
        if g == "b":
            x, z = x-k*y, z-k*t
        else:
            y, t = y+k*x, t+k*z
    return x, y, z, t


def column(x, y):
    """Lift the primitive column up to sign by shears and a quarter turn."""
    word = ()
    while y:
        q, r = divmod(x, y)
        word += power("a", q) + inv(a+b+a)
        x, y = y, -r
    assert abs(x) == 1
    return word


def norm_reps(k, sign):
    """Primitive solutions of x^2-xy+sign*y^2=k up to the stabilizer."""
    if k == 0 or (sign == 1 and k < 0):
        return
    bound = 2*k if sign == 1 else isqrt(9*k*k//5)
    seen = set()
    for y in range(isqrt(bound)+1):
        sq = 4*k+(1-4*sign)*y*y
        if sq < 0 or isqrt(sq)**2 != sq:
            continue
        for delta in sorted({isqrt(sq), -isqrt(sq)}):
            x = (y+delta)//2
            if (y+delta) % 2 or x*x+y*y > bound or gcd(x, y) != 1:
                continue
            root = (x*pow(y, -1, abs(k))) % abs(k)
            if root not in seen:
                seen.add(root)
                yield x, y


def divisors(n):
    assert n > 0
    for i in range(1, isqrt(n)+1):
        if n % i == 0:
            yield i
            if i*i != n:
                yield n//i


def exchange_parameters(trace):
    """n, z, reversal of first piece, reversal of second piece."""
    m = trace-2
    if m <= 0:
        return
    for f in (0, 1):
        s = 1-2*f
        # Equal orientation. The factors differ by 2v.
        for r in divisors(4*m):
            for d in (r, -r):
                e = 4*m//d
                if (e-d) % 2:
                    continue
                v = (e-d)//2
                if v % 2 == 0 or (d+3) % v:
                    continue
                h = (d+3)//v
                if h >= 3 and h % 2:
                    yield (h-1)//2, s*((v-1)//2), f, f
        # Opposite orientation. z divides m and A+1 is an even square.
        for r in divisors(m):
            for z in (r, -r):
                if (m//z + 3*s) % z:
                    continue
                sq = (m//z + 3*s)//z + 1
                if sq < 16:
                    continue
                k = isqrt(sq)
                if k*k == sq and k % 2 == 0:
                    yield k//2-1, z, f, 1-f


def positive(w, trace):
    if w not in (1, 3) or trace % 2:
        return
    if w == 1 and trace == 2:
        yield inv(a)+c+b
        return
    if w == 3:
        rows = [(1, 1-trace, 1, a+b)]
    else:
        rows = [(1, trace-1, -1, a+b), (-1, trace-3, 1, a+inv(b))]
    for sign, k, twist, base in rows:
        for x, y in norm_reps(k, sign):
            p = column(x, y)
            yield base + p + power("c", twist) + inv(p)
    if w == 1:
        for n, z, f, g in exchange_parameters(trace):
            left = power("b", -n) + a + inv(b)
            right = power("b", n+1) + inv(a) + b
            if f:
                left = left[::-1]
            if g:
                right = right[::-1]
            for twist in (1, -1):
                turn = power("c", twist) + power("a", z-twist)
                yield left + turn + right + inv(turn)


def combine(word):
    runs = []
    for g, k in word:
        if runs and runs[-1][0] == g:
            k += runs.pop()[1]
        if k:
            runs.append((g, k))
    return tuple(runs)


def representatives(w, trace):
    for word in positive(abs(w), trace):
        word = combine(word)
        if w < 0:
            word = mirror(word)
        x, _, _, t = integral(word)
        assert x+t == trace and sum(k for _, k in word) == w
        perm = list(range(4))
        for letter, k in word:
            i = "abc".index(letter)
            if k % 2:
                perm[i], perm[i+1] = perm[i+1], perm[i]
        assert len({0, perm[0], perm[perm[0]], perm[perm[perm[0]]]}) == 4
        yield word


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("writhe", type=int)
    parser.add_argument("trace", type=int)
    args = parser.parse_args()
    words = list(representatives(args.writhe, args.trace))
    for word in words:
        print(" ".join(g if k == 1 else f"{g}^{k}" for g, k in word))
    print(f"{len(words)} representatives before braid conjugacy tests")


if __name__ == "__main__":
    main()
