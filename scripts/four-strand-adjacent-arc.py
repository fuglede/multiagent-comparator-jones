"""Verify the trace table in notes/four-strand-adjacent-arc.md.

All polynomials are Laurent polynomials in y = -t over the integers.
The finite cases are exponent sums, not braid words.
"""


def add(*polys):
    total = {}
    for poly in polys:
        for i, a in poly.items():
            total[i] = total.get(i, 0) + a
    return {i: a for i, a in total.items() if a}


def mul(*polys):
    value = {0: 1}
    for poly in polys:
        value = add(*({i+j: a*b for i, a in poly.items()} for j, b in value.items()))
    return value


def bar(poly):
    return {-i: a for i, a in poly.items()}


def quotient_if_exact(poly, divisor):
    """Return None for a nonzero remainder. Require a unit top coefficient."""
    assert abs(divisor[max(divisor)]) == 1
    quotient = {}
    lower = min(poly, default=0) - min(divisor)
    while poly:
        k = max(poly) - max(divisor)
        if k < lower:
            return None
        term = {k: poly[max(poly)] * divisor[max(divisor)]}
        quotient = add(quotient, term)
        poly = add(poly, mul({0: -1}, divisor, term))
    return quotient


def divide(poly, divisor):
    quotient = quotient_if_exact(poly, divisor)
    assert quotient is not None, "nonzero remainder"
    return quotient


def standard_trace(w, folded):
    """The unique three-dimensional trace required by unit Jones."""
    s = {1: -1, -1: -1}
    r = (w+1)//2
    rhs = {-r: (-1)**(r % 2), 1-r: -(-1)**(r % 2)}
    return divide(add(rhs, {0: 1}, mul({0: -1}, add(folded, s, mul(s, s)))),
                  add(s, {0: 1}))


def data(w, m):
    k = w-2-6*m
    eps = (-1)**(m % 2)
    a = k+1
    geometric = divide(add({a: 1}, {0: -1}), {1: 1, 0: -1})
    folded = mul({3*m: eps}, add({a: 1}, {1: 1}, mul({1: -1}, geometric)))
    standard = standard_trace(w, folded)
    f = divide(mul({-2*m: 1, -2*m-2: -1}, standard), {0: 1, 1: 1})
    assert -11 <= k <= 5 and -9 <= min(f) <= max(f) <= 2
    return k, eps, f


def traces(ell, n, eps, f):
    common = add({n-ell: 1}, mul({n-1: eps}, bar(f)))
    return (add(common, {ell: eps}, mul({1: 1}, f)),
            add(common, {ell-1: -eps}, mul({0: -1}, f)))


def counts(poly, m, n):
    """All possible cyclic R counts from the top two coefficients."""
    if not poly:
        return [1] if m % 2 and n == 0 else []
    high = max(poly)
    width = high-min(poly)
    options = [0] if m % 2 == 0 and poly == add({n: 1}, {0: 1}) else []
    if abs(poly[high]) != 1:
        return options
    excess = poly.get(high-1, 0)*poly[high]
    for j in range(1, width//3+1):
        if (j-m) % 2 or width < 2*j+abs(n):
            continue
        if not 0 <= excess <= min(j, width-3*j):
            continue
        if excess == 0:
            if width != 3*j or (j-n) % 2 or poly[high] != (-1)**(((j-n)//2) % 2):
                continue
        options.append(j)
    return options


def forms(poly, n, options):
    """Check the complete trace for j <= 2, returning unordered exponents."""
    s = {1: 1, 0: 1, -1: 1}
    square = mul(s, s)
    result = []
    for j in options:
        if j == 0:
            result.append(())
        elif j == 1:
            if poly == mul(s, add({n: 1}, {0: -1})):
                result.append((n,))
        else:
            assert j == 2
            length = max(poly)-min(poly)-4
            for a in range(-length, n//2+1):
                b = n-a
                if not a*b or abs(a)+abs(b) != length:
                    continue
                trace = add(mul(square, add({0: 1}, {n: 1})),
                            mul(add({0: 1}, mul({0: -1}, square)), add({a: 1}, {b: 1})))
                if trace == poly:
                    result.append((a, b))
    return result


EXPECTED = [
    (1, 0, -2, 1, (), (0,)),
    (1, 0, 0, -1, (), (-2,)),
    (1, 0, 2, -3, (-2, -1), (-4,)),
    (1, 1, -5, -2, (-2,), ()),
    (1, 1, -1, -6, (-6,), ()),
    (1, -1, -1, 6, (6,), (1, 4)),
    (1, -1, 3, 2, (2,), ()),
    (3, 0, 0, 1, (), (0,)),
    (3, 1, -3, -2, (-2,), ()),
    (3, 1, -1, -4, (-4,), ()),
]


def burau_column(word, j):
    """Column j (one-based) in the standard reduced Burau representation."""
    x = [{} for _ in range(5)]
    x[j] = {0: 1}
    for letter in reversed(word):
        i = abs(letter)
        if letter > 0:
            x[i] = add(mul({1: -1}, x[i-1]), mul({1: 1}, x[i]), x[i+1])
        else:
            x[i] = add(x[i-1], mul({-1: 1}, x[i]), mul({-1: -1}, x[i+1]))
    return x[1:-1]


def burau_trace(word):
    return add(*(burau_column(word, j)[j-1] for j in (1, 2, 3)))


def check_representative(w, m, ell, word):
    assert sum(1 if i > 0 else -1 for i in word) == w
    _, _, f = data(w, m)
    tr = burau_trace(word)
    assert mul({-2*m: 1, -2*m-2: -1}, tr) == mul({0: 1, 1: 1}, f), (w, m, ell, word)


def representatives(m, ell, n, first, second):
    def power(i, k):
        return [i if k > 0 else -i]*abs(k)

    start = [1, 2]+power(1, ell+m)
    omega = [2, 1, 1, 2]
    inv = [-2, -1, -1, -2]
    if not first:
        yield start+power(3, n)
    elif not second:
        if m == 1:
            yield start+[3]+omega+power(3, n)
        else:
            yield start+inv+power(3, n-1)
    elif m == -1:
        for q in second:
            yield start+power(3, q)+inv+power(3, 5-q)
    else:
        for i in first:
            yield start+inv+power(3, i)+omega+power(3, -3-i)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    rows = []
    for w, m in [(1, 0), (1, 1), (1, -1), (3, 0), (3, 1), (3, 2)]:
        k, eps, f = data(w, m)
        for ell in range(-23, 24):
            n = k-ell
            a, b = traces(ell, n, eps, f)
            first = counts(a, m, n)
            second = counts(b, m+1, n-1)
            if not first or not second:
                continue
            assert max(first+second) <= 2
            for x in forms(a, n, first):
                for z in forms(b, n-1, second):
                    rows.append((w, m, ell, n, x, z))
    assert rows == EXPECTED
    print("w M ell N   W   omega W")
    for w, m, ell, n, first, second in rows:
        print(w, m, ell, n, first, second)
        for word in representatives(m, ell, n, first, second):
            check_representative(w, m, ell, word)


if __name__ == "__main__":
    main()
