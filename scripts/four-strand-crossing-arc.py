"""Exact certificate for notes/four-strand-crossing-arc.md.

Six pairs of integers (w, m), each with 49 exponent sums N to check.
Replay the reductions of the two longest words by local Artin relations.
"""
from pathlib import Path
from runpy import run_path

arc = run_path(str(Path(__file__).with_name("four-strand-adjacent-arc.py")))
add, mul, bar, divide = (arc[name] for name in ("add", "mul", "bar", "divide"))
counts, forms = arc["counts"], arc["forms"]


def data(w, m):
    k = w-3-6*m
    eps = (-1)**((m-1) % 2)
    d = k+1
    geometric = divide(add({d: 1}, {0: -1}), {1: 1, 0: -1})
    folded = mul({3*m: -eps}, add({d: 1}, {2: 1}, mul({1: -1, 2: -1}, geometric)))
    standard = arc["standard_trace"](w, folded)
    f = mul({-1-2*m: 1, -2*m: -1}, standard)
    assert -12 <= k <= 4 and -9 <= min(f) <= max(f) <= 4
    return k, eps, f, standard


def traces(ell, n, eps, f):
    p = add(f, {ell: eps, ell+1: eps})
    numerator = add(mul({n: eps}, bar(p)), mul({0: -1}, p))
    # Test the remainder modulo y²+1 before exact division.
    if add(*({i % 2: a*(-1)**((i//2) % 2)} for i, a in numerator.items())):
        return None
    b = divide(numerator, {1: 1, -1: 1})
    return add(p, mul({1: 1}, b)), b


def options(poly, parity, n):
    for j in counts(poly, parity, n):
        if j <= 1:
            if forms(poly, n, [j]):
                yield j
            continue
        top = max(poly)
        e, u, v = (poly.get(top-i, 0)*poly[top] for i in (1, 2, 3))
        if e == 0 and (u > 0 or v != 2*u):
            continue
        if e == 1:
            r = top-min(poly)-3*j+1
            d = 1-(r == 2)-u
            incident = v + 3*d + (r in (2, 3))
            if not 0 <= incident <= min(2, 2*d):
                continue
        yield j


EXPECTED = [
    (1, 0, -4, 2, (-4,), (-3, -1)),
    (1, 0, -1, -1, (-1,), ()),
    (1, 0, 0, -2, (0,), ()),
    (1, 1, -7, -1, (), (-7,)),
    (1, 1, -2, -6, (), (-2,)),
    (1, -1, 1, 3, (), (1,)),
    (1, -1, 2, 2, (), (2,)),
    (1, -1, 6, -2, (1, 5), (6,)),
    (3, 0, 0, 0, (0,), ()),
    (3, 0, 1, -1, (1,), ()),
    (3, 1, -5, -1, (), (-5,)),
    (3, 1, -2, -4, (), (-2,)),
]


def inverse(s):
    return s[::-1].swapcase()


def rotations(s):
    return {s[i:]+s[:i] for i in range(len(s))}


MOVES = {
    1: ["CabcccccAABBB", "CbcccccAABBBa", "BabcBccccAABB", "BabAcBccccAAB",
        "ABabAAcBccccA", "BbAAcBccccAbA"],
    5: ["CabcAABBaaaaB", "CbcAABBaaaaBa", "BabcBAABBaaaa", "AcBAABBaaaaab",
        "ABAABBaaaaabc", "BABBaaaaabcBA", "BABaaaaabcBAA", "AaaaaabcBAAAB"],
}


def shorten(word, moves):
    relations = {}
    for rel in ("abaBAB", "bcbCBC"):
        for s in rotations(rel) | rotations(inverse(rel)):
            relations[s[:3]] = inverse(s[3:])
    for s in moves:
        assert s in rotations(word)
        if s[0] == inverse(s[1]):
            assert s == moves[-1]
            return s[2:]
        if s[:2].lower() in ("ac", "ca"):
            word = s[1]+s[0]+s[2:]
        else:
            word = relations[s[:3]]+s[3:]
    raise AssertionError("Expected a cancellation")


def power(s, k):
    return s*k if k >= 0 else inverse(s)*(-k)


def representatives(m, n, ell, first, second):
    """Pairs of words before and after the simplifications in the proof."""
    g = "cbbbacbac"
    j = "acbaab"
    a = power("a", ell)
    c = power("c", n)
    if not first or not second:
        original = g+power(j, m-1)+a+c
        if m == 0:
            yield original, "Bcbab"+a+c
        elif m == 1:
            yield original, "bbbacb"+power("a", ell+1)+power("c", n+2)
        else:
            assert m == -1
            yield original, "cb"+inverse("acbac")+a+c
    elif m == 0:
        for p in second:
            q = n-p
            yield (g+a+power("c", p)+inverse(j)+power("c", q),
                   "bbcc"+power("a", p)+"BCab"+power("c", q+1))
    else:
        assert m == -1
        for p in first:
            q = n-p
            word = g+inverse(j)+power("c", p)+inverse(j)+power("c", q)+a
            reduced = "BB"+power("a", p-1)+"BCab"+power("c", q)+a
            yield word, shorten(reduced, MOVES[p])


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    rows = []
    for w, m in [(1, 0), (1, 1), (1, -1), (3, 0), (3, 1), (3, 2)]:
        k, eps, f, _ = data(w, m)
        for n in range(-24, 25):
            ell = k-n
            pair = traces(ell, n, eps, f)
            if pair is None:
                continue
            a, b = pair
            first = list(options(a, m-1, n))
            second = list(options(b, m, n))
            if not first or not second:
                continue
            assert max(first+second) <= 2
            for x in forms(a, n, first):
                for z in forms(b, n, second):
                    rows.append((w, m, n, ell, x, z))
    assert rows == EXPECTED
    print("w m N ell   X   rX")
    for w, m, n, ell, first, second in rows:
        print(w, m, n, ell, first, second)
        standard = data(w, m)[-1]
        for original, short in representatives(m, n, ell, first, second):
            assert len(short) <= 11
            for word in (original, short):
                signed = ["abc".index(s.lower())+1 if s.islower() else
                          -"ABC".index(s)-1 for s in word]
                assert sum(1 if i > 0 else -1 for i in signed) == w
                assert arc["burau_trace"](signed) == standard, word


if __name__ == "__main__":
    main()
