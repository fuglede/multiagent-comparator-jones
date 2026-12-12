"""Gram and degree certificate for notes/four-strand-shared-crossing.md.

All signs use integers. The finite polynomial tests determine sixteen rows
of degree data. Check only the normal forms with those degrees and sums.
"""
from pathlib import Path
from runpy import run_path

middle = run_path(str(Path(__file__).with_name("four-strand-middle-power.py")))
arc = middle["arc"]
add, mul, bar = (arc[name] for name in ("add", "mul", "bar"))
sub, geometric = middle["sub"], middle["geometric"]
inverse, power = (middle["crossing"][name] for name in ("inverse", "power"))
G = {"single": "cbbCab", "all": "bcbcbcb"}
U = "cbaab"
LINE = {0: 1, 1: -1}  # 1-y
DET = mul(LINE, {0: 1, 2: 1})


def signed(word):
    return [("abc".index(s.lower())+1)*(1 if s.islower() else -1) for s in word]


def column(word):
    """First column in the orthogonal basis multiplied by 1-y."""
    u, v, z = arc["burau_column"](signed(word), 1)
    return sub(mul(LINE, u), v), (add(mul(LINE, z), mul({1: 1}, v)), v)


def inputs():
    for w, m in middle["inputs"](3):
        yield "single", w, m
    for w in (-3, -1, 1, 3):
        for m in range(-3, 3):
            d = w-1-6*m
            if d in (0, 2, 4):
                if (w, d) in ((1, 0), (3, 2), (-3, 2), (-1, 4)):
                    yield "all", w, m
            elif abs(2*(m+(d > 4))-w) == 1:
                yield "all", w, m


def data(kind, w, m):
    j = 3 if kind == "single" else 1
    d = w-j-6*m
    folded = mul({3*m: (-1)**(m % 2)},
                 add({d: 1}, {j: 1}, mul({1: -1}, geometric(j), geometric(d))))
    trace = arc["standard_trace"](w, folded)
    return trace, m-(kind == "all"), d-(kind == "single")


def second(trace, h, w):
    return add(mul(trace, h), mul({w: -1}, LINE, bar(trace)), mul({w+1: -1}, bar(h)))


def gram(trace, h, w):
    j = second(trace, h, w)
    numerator = add(mul(LINE, LINE, LINE), mul({1: 2}, LINE, h, bar(h)),
                    mul({1: 1}, LINE, j, bar(j)), mul({1: -1}, h, h, bar(j)),
                    mul({2: 1}, bar(h), bar(h), j))
    return arc["quotient_if_exact"](numerator, DET)


def at_minus_one(f):
    return sum(c*(-1)**(i % 2) for i, c in f.items())


def nonnegative(f):
    """Necessary condition for a Laurent norm at y+y^-1 = x/16."""
    assert f == bar(f)
    for x in range(-32, 33):
        a, b = 2, x
        value = f.get(0, 0)
        for i in range(1, max(f)+1):
            # b = 16^i (y^i + y^-i). Keep the partial sum at scale 16^i.
            value = 16*value+b*f.get(i, 0)
            a, b = b, x*b-256*a
        if value < 0:
            return False
    return True


def gram_rows():
    for kind, w, m in inputs():
        trace, exponent, k = data(kind, w, m)
        h, _ = column(G[kind])
        sign = at_minus_one(h)
        assert abs(sign) == 1
        j = second(trace, mul({0: sign}, h), w)
        assert at_minus_one(j) == -4
        energy = sum(i*i*abs(c) for i, c in j.items() if (-1)**(i % 2)*c < 0)
        assert 37 <= energy <= 1416
        for shift in range(-59, 60):
            if 4*shift*shift >= 10*energy:
                continue
            ell = shift-2*exponent
            f = gram(trace, mul({shift: (-1)**(exponent % 2)}, h), w)
            if f is None:
                continue
            if nonnegative(f):
                assert at_minus_one(f) == 1
                yield kind, w, m, ell, k-ell, max(f)


def heights(v, first):
    """(degree at infinity, degree at zero) after coordinate rescaling."""
    return max(v)-2*first, -min(v)+first


def edge_heights(kind, p, q):
    if kind == "single":
        return (2 if p == 0 else 3+abs(p), 1 if q == 0 else 4+abs(q))
    return (4 if p == 0 else 5+max(-p-4, 0)+max(p, 0),
            4 if q == 1 else 5+max(q-1, 0)+max(-q-3, 0))


def check_edges():
    r = (({1: 1, 0: 1, -1: 1}, {3: -1, 2: -1, 1: -1, 0: -1}),
         ({-1: 1, -2: 1}, {1: -1, 0: -1, -1: -1}))
    for kind, g in G.items():
        for i, word in enumerate((inverse(g), g)):
            _, (a, b) = column(word)
            # Equal-degree cases at infinity and zero. All other powers
            # have unique dominant terms in each row.
            for place, direction in enumerate((1, -1)):
                k = direction*(heights(b, False)[place]-heights(a, True)[place])
                x, z = (add(mul(u, {k: 1}, a), mul(v, b)) for u, v in r)
                assert heights(x, True) == heights(z, False)
                assert sum(heights(x, True)) == edge_heights(kind, -k, k)[i]


def internal(count, total, length):
    """Ordered nonzero exponents with prescribed sum and absolute sum."""
    if length < count or abs(total) > length or (length-total) % 2:
        return
    if count == 0:
        if length == 0:
            yield ()
        return
    limit = length-count+1
    for a in range(-limit, limit+1):
        if a:
            for tail in internal(count-1, total-a, length-abs(a)):
                yield (a,)+tail


def forms(kind, exponent, n, degree):
    if exponent % 2 == 0:
        yield (n,)
    else:
        for p in range(-degree-4, degree+5):
            q = n-p
            _, right = edge_heights(kind, p, q)
            extra = (1+abs(p) if kind == "single"
                     else 3+max(p, -4)+max(-p, 0))
            if p == 0 or right+extra == degree:
                yield p, q
    for j in range(2+exponent % 2, (degree+2)//3+1, 2):
        for p in range(-degree-4, degree+5):
            for q in range(-degree-3, degree+4):
                length = degree-sum(edge_heights(kind, p, q))-2*(j-2)
                for inner in internal(j-1, n-p-q, length):
                    yield (p,)+inner+(q,)


def lift(powers, exponent):
    return power(U, exponent-len(powers)+1)+U.join(power("c", i) for i in powers)


def survivors(row):
    kind, w, m, ell, n, degree = row
    trace, exponent, _ = data(kind, w, m)
    front = G[kind]+power("a", ell+exponent)
    for powers in forms(kind, exponent, n, degree):
        word = signed(front+lift(powers, exponent))
        assert sum(1 if i > 0 else -1 for i in word) == w
        if arc["burau_trace"](word) == trace:
            yield powers


def cancel(word):
    stack = []
    for c in word:
        if stack and stack[-1] == c.swapcase():
            stack.pop()
        else:
            stack.append(c)
    return "".join(stack)


def reverse(word):
    """Right reversing. Each replacement is a consequence of an Artin relation."""
    for _ in range(3000):
        k = next((i for i in range(len(word)-1)
                  if word[i].isupper() and word[i+1].islower()), None)
        if k is None:
            return word
        a, b = word[k].lower(), word[k+1]
        if a == b:
            step = ""
        elif {a, b} == {"a", "c"}:
            step = b+inverse(a)
        else:
            step = b+a+inverse(a+b)
        word = word[:k]+step+word[k+2:]
    raise AssertionError("Reversing exceeded its bound")


def equal(left, right):
    # Reverse, mirror and reverse again. Only success is used.
    relation = cancel(left+inverse(right))
    assert not reverse(reverse(relation).swapcase()), (left, right)


def check_reduction(row, powers):
    kind, w, m, ell, n, _ = row
    trace, exponent, _ = data(kind, w, m)
    h = ell+exponent
    word = G[kind]+power("a", h)+lift(powers, exponent)
    if kind == "all":
        if exponent == -2:
            x = "c"
            z = word+x+inverse(word)
            equal(x+z+x, z+x+z)
        else:
            assert exponent == -1 and len(powers) == 2
            front = G[kind]+power("a", h)
            short = front+power("c", powers[0])+inverse(U)+power("c", powers[1])
            equal(word, short)
            x = "b"
            z = short+x+inverse(short)
            equal(x+z, z+x)
        return
    conjugator = "c"
    if exponent == -1:
        assert powers == (0, n)
        reduced = "bbCAB"+power("a", h)+power("c", n)
    elif exponent == 1:
        assert powers == (0, n)
        reduced = "babaaa"+power("b", n+1)+"cb"+power("a", h)
    elif len(powers) == 1:
        assert exponent == 0
        conjugator = ""
        reduced = word
    else:
        assert exponent == 0 and len(powers) == 3 and powers[0] == 0
        _, i, q = powers
        if q == 0:
            conjugator = inverse(U)+"c"
            reduced = "bccaB"+power("a", h+1)+power("c", i)
        else:
            assert h == 2
            center = "ababab"
            if q == -1:
                reduced = "bbA"+power("b", i)+"CB"+center
            else:
                assert i == -1
                conjugator = power("c", -q)
                reduced = "ABC"+power("b", q+1)+"aaB"+center
    equal(word, conjugator+reduced+inverse(conjugator))
    assert len(reduced) <= 11 or reduced.lower().count("c") == 1
    assert arc["burau_trace"](signed(reduced)) == trace


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    check_edges()
    rows = list(gram_rows())
    assert len(rows) == 16
    count = 0
    print("loop w m ell N span   exponents")
    for row in rows:
        possible = list(survivors(row))
        print(*row, possible)
        for powers in possible:
            check_reduction(row, powers)
            count += 1
    assert count == 23
    print(count, "reductions verified")


if __name__ == "__main__":
    main()
