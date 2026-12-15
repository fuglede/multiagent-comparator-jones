#!/usr/bin/env python3
"""Check arbitrary outside components for notes/jones-pair-twins.md."""
from fractions import Fraction
from itertools import combinations
from math import factorial
from pathlib import Path
from runpy import run_path

cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
tree, sparse = cycles["tree"], cycles["sparse"]
flow = sparse["flow"]
Taylor = cycles["triangle"]["Taylor"]


def triangles(base, t, offset):
    """Attach t short triangles at pair 0."""
    for k in range(t):
        i = base.index(0)
        u = 2*k+1
        z = offset+k
        base[i:i+1] = [u, u+1, 0, z, u, u+1, z]


def seven(t, b):
    n = 2*t+1
    c, w, z, y, d, a, other = range(n, n+7)
    base = [c, w, z, 0, y, w, d, a, 0, other, d, c, y, z, other, a]
    triangles(base, t, n+7)
    return sparse["expand"](base, [0]*n, [b]+[3]*(n-1))


def chain(length):
    t = length-1
    n = 2*t+1
    path = [0]+[z for i in range(1, length+1) for z in (i, i-1)]+[length]
    base = []
    for z in path:
        if not z:
            base.append(0)
        else:
            v = n+2*(z-1)
            base.extend([v+1, v] if v in base else [v, v+1])
    triangles(base, t, n+2*length)
    return sparse["expand"](base, [0]*n, [4*t+2]+[3]*(n-1))


def promote(word, signs, u, v):
    """Realize the extra cancelling pair on two positive twins."""
    n = len(signs)
    ns, _, _ = sparse["two"]["directed"](word, signs)
    assert signs[u] == signs[v] == 1 and ns[u]-{v} == ns[v]-{u}
    result = []
    for i in word:
        if i == u:
            if u not in result:
                result.extend([n, n+1, u, v, n+1, n])
            else:
                result.extend([u, v] if v in ns[u] else [v, u])
        elif i != v:
            result.append(i)
    new = signs+[-1, 1]
    check, _, _ = sparse["two"]["directed"](result, new)
    assert check[n] == check[n+1] == {u, v}
    assert [s-{n, n+1} for s in check[:n]] == ns
    return result, new


def check_promotion():
    for base in [[0, 1, 2]*2, [0, 1, 2, 3, 1, 0, 3, 2]]:
        signs = [1]*(len(base)//2)
        poly = flow["evaluate"](*flow["binary_data"](base, signs))
        new = promote(base, signs, 0, 1)
        assert flow["evaluate"](*flow["binary_data"](*new)) == poly
    for length in (3, 6):
        w, s = chain(length)
        part, = cycles["analyze"](w, s)["summands"]
        assert part["result"] == "Jones differs from one"
        assert len(part["twins"]) == length-2
        for u, v in part["twins"]:
            w, s = promote(w, s, u-1, v-1)
        again = tree["detect"](w, s, sparse["analyze"](w, s))
        for key in ("fourth", "fifth"):
            assert part[key] == again[key]
        # Independent recursion. Take the whole chain as formal pairs.
        t = length-1
        edges = [e for j in range(1, 2*t+1, 2) for e in combinations((0, j, j+1), 2)]
        labels = [(j, j+1) for j in range(1, 2*t+1, 2)]
        edges.append((0, 2*t+1))
        edges.extend((j, j+1) for j in range(2*t+1, 2*t+length))
        x = [0]+[1]*(2*t)+[2]*(length-1)+[1]
        poly = tree["polynomial"](edges, labels, x)
        assert series(poly).c == [1, 0, 0, 0, part["fourth"], part["fifth"]]


def series(poly):
    return Taylor([Fraction(sum(i**j*c for i, c in poly.items()), factorial(j))
                   for j in range(6)])


def check_seven():
    X = Taylor([Fraction(-1, factorial(i)) for i in range(6)])
    q = 2-X-X**-1
    C = (1-X**2)/q
    H = C+X**2
    B = (q-1)*C
    Z = H+B*X**2
    P = B*X**2/Z
    M = (H+B*X**4)/Z**2
    U = X*(H+B*X)**2+(1-X)*(H**2+(q-1)*(C*X)**2)
    R = 2*X*(1-X)/q
    A = X**2+R
    n = q/2-1
    V = X**-4*(X*(A+n*R*X)**2+(1-X)*(A**2+n*(R*X)**2))
    assert (V/U-1).c[:4] == [0, 0, 8, 28]
    for b in (2, 4):
        word, signs = seven(0, b)
        sparse["two"]["directed"](word, signs)
        full = flow["evaluate"](*flow["binary_data"](word, signs))
        assert series(full).c == (H*U+B*X**(4-b)*V).c
    # Short triangle conditional on the old pair, summed at the two new sites.
    F = C*X**-3
    diag = (1-X)*(H**2+(q-1)*F**2)
    zero = X*(H+(q-1)*F)**2+diag
    active = X**-4*(X*(H-F)**2+diag)
    for r in (0, 1):
        tilted = P*X**(2*r)/(1+P*(X**(2*r)-1))
        scalar = (U+tilted*(V-U))/(Z**3*M**4)
        assert scalar.c == [1, 0, 0, 0, -36-24*r, -294-216*r]
        t = 4+r
        b = 4*t+2-2*r
        w, s = seven(t, b)
        info, = cycles["analyze"](w, s)["summands"]
        assert "seven" in info and not info["twins"]
        full = H*U*zero**t+B*X**(2*r+2)*V*active**t
        assert full.c == [1, 0, 0, 0, info["fourth"], info["fifth"]]
        assert info["fifth"] < 6*info["fourth"]


if __name__ == "__main__":
    check_promotion()
    check_seven()
    print("Verified twin promotions, the two positive chains and the seven-vertex remainder.")
