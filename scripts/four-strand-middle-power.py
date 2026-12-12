"""Exact arithmetic for notes/four-strand-middle-power.md.

Bound j by a sparse characteristic polynomial, then check the remaining
cyclic trace data. No enumeration of braid words.
"""
from pathlib import Path
from runpy import run_path

crossing = run_path(str(Path(__file__).with_name("four-strand-crossing-arc.py")))
arc = crossing["arc"]
add, mul, bar, divide = (arc[name] for name in ("add", "mul", "bar", "divide"))
quotient = arc["quotient_if_exact"]
options, forms = crossing["options"], crossing["forms"]


def sub(f, g):
    return add(f, mul({0: -1}, g))


def geometric(n):
    return divide(sub({n: 1}, {0: 1}), {1: 1, 0: -1})


def inputs(j):
    for w in (-3, -1, 1, 3):
        for m in range(-3, 3):
            k = w-j-6*m
            if k == 0:
                if (w, j) in ((-3, 3), (-1, 5)):
                    yield w, m
            elif abs(2*(m+(k > 0))-w) == 1:
                yield w, m


def parabolic(w, m):
    eps = (-1)**(m % 2)
    return arc["standard_trace"](w, add({3*m: eps}, {w-3*m: eps}))


def characteristic(w, m):
    eps = (-1)**(m % 2)
    t = parabolic(w, m)
    # chi(eps * z), ascending in z
    return [{w: -1}, mul({w: eps}, bar(t)), mul({0: -1}, t), {0: eps}]


def substitute(chi, scale, u, modulus=None):
    """Substitute y=x^scale and z=x^u, optionally modulo x^modulus-1."""
    terms = {}
    for i, coefficient in enumerate(chi):
        for d, c in coefficient.items():
            n = scale*d+i*u
            if modulus is not None:
                n %= modulus
            terms[n] = terms.get(n, 0)+c
    return {d: c for d, c in terms.items() if c}


def collision_bound(w, m):
    chi = characteristic(w, m)
    widths = []
    for i in (1, 2, 3):
        for b in chi[i]:
            p = substitute(chi, i, w-b)
            assert p
            widths.append(max(p)-min(p))
    return max(widths)


def residues(j, w, m):
    chi = characteristic(w, m)
    return {u for u in range(j) if not substitute(chi, 1, u, j)}


def remaining():
    bounds = {(-3, -3): 42, (-3, -2): 24, (-1, -2): 28,
              (-1, 0): 8, (1, 0): 8, (3, 2): 24}
    for pair, bound in bounds.items():
        assert collision_bound(*pair) == bound
    special = {(-3, -1), (-1, -1), (1, 1), (3, 1)}
    for w, m in special:
        assert parabolic(w, m) == {2*m: -1}
    cases = []
    for j in range(3, max(bounds.values())+1, 2):
        for w, m in inputs(j):
            if j >= 7:
                if (w, m) in special:
                    continue  # Excluded by the derivative argument.
                if j > bounds[w, m]:
                    continue
            allowed = residues(j, w, m)
            if allowed:
                cases.append((j, w, m, allowed))
    assert [(j, w, m, u) for j, w, m, u in cases if j >= 7] == [(9, -3, -3, {4, 7})]
    return cases


def traces(j, w, m, allowed):
    k = w-j-6*m
    eps = (-1)**(m % 2)
    q = geometric(j)
    folded = mul({3*m: eps}, add({k: 1}, {j: 1}, mul({1: -1}, geometric(k), q)))
    standard = arc["standard_trace"](w, folded)
    assert standard == sub(parabolic(w, m), mul({3*m+1: eps}, geometric(k), q))
    f = mul({2: 1, 0: -1}, {-2*m: 1}, standard)
    assert -14 <= k <= 12 and -11 <= min(f) <= max(f) <= 12
    p = add({2: 1, 0: -1}, q)
    alpha = sub({2: 1, 0: -1}, mul({1: 1, 2: 1}, q))
    det = mul({1-j: 1, 2-j: 1}, q, q)
    assert det == add(mul(p, {-1: 1}, bar(q)), mul(bar(p), {2: 1}, q))
    for n in range(-39, 40):
        ell = k-n
        if (ell+2*m) % j not in allowed:
            continue
        rhs = sub(f, mul(alpha, {ell: eps}))
        dual = mul({n: eps}, bar(rhs))
        b = quotient(sub(mul(p, dual), mul(bar(p), rhs)), det)
        if b is None:
            continue
        a = quotient(add(mul({-1: 1}, bar(q), rhs), mul({2: 1}, q, dual)), det)
        if a is None:
            continue
        first = list(options(a, m, n))
        second = list(options(b, m+1, n-1))
        if not first or not second:
            continue
        assert max(first+second) <= 2
        for x in forms(a, n, first):
            for z in forms(b, n-1, second):
                yield (j, w, m, ell, n, x, z), standard


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    cases = remaining()
    rows = [item for args in cases for item in traces(*args)]
    assert [row for row, _ in rows] == [
        (3, -3, -1, 0, 0, (0,), ()),
        (3, -1, -1, 0, 2, (2,), ()),
        (5, -1, -1, 0, 0, (0,), ()),
        (5, 1, -1, 0, 2, (2,), ()),
    ]
    print(len(cases), "triples (j,w,M) after the root-of-unity test")
    print("j w M ell N   W   omega W")
    for row, standard in rows:
        print(*row)
        j, w, _, _, n, _, _ = row
        word = [2]*j+[-1, -2, -1, -1, -2, 3*(n-1)]
        assert len(word) <= 11 and sum(1 if i > 0 else -1 for i in word) == w
        assert arc["burau_trace"](word) == standard


if __name__ == "__main__":
    main()
