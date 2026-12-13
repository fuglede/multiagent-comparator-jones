#!/usr/bin/env python3
"""All closing three-braids at fixed n and six tests for unbounded n.

Use the rational tangle input of jones-periodic-three.py, or import
analyze(a, m, n) with blocks over y=-t. See notes/jones-singular-powers.md.
"""

import argparse
import json
from pathlib import Path
import runpy

powers = runpy.run_path(str(Path(__file__).with_name("jones-zero-through-powers.py")))
base = powers["base"]
three, loci, add, sub, mul, shift, one, delta, trace, det, times, braid, power, inv = (
    base[k] for k in ("three", "loci", "add", "sub", "mul", "shift", "one", "delta",
                      "trace", "determinant", "times", "braid", "power", "inv"))
s = {1: -1, -1: -1}
pairs = ((1, -1, 0), (-1, 1, 0), (1, 3, 1), (3, 1, 1), (-1, -3, -1), (-3, -1, -1))


def rational(start, moves):
    x, y, z, h, a = three["vector"](start, moves)
    raw = [[add(a, mul(x, delta), y), add(x, mul(y, delta))],
           [add(mul(z, delta), h), add(a, z, mul(h, delta))]]
    r = next((k+i-j for i, row in enumerate(raw)
              for j, f in enumerate(row) for k in f), next(iter(a), 0)) % 2
    assert all(k % 2 == r for k in a)
    assert all((k+i-j) % 2 == r for i, row in enumerate(raw)
               for j, f in enumerate(row) for k in f)
    return {(k-r)//2: v*(-1)**(((k-r)//2) % 2) for k, v in a.items()}, base["convert"](raw)


def scale(m, exponent=0, sign=1):
    return [[shift(f, exponent, sign) for f in row] for row in m]


def normalize(a, m):
    """Use one change of basis for all powers if possible."""
    assert not sum(a.values()) and not sum(det(m).values())
    sign = sum(trace(m).values())
    repeated = abs(sign) == 1
    if repeated:
        a, m = shift(a, 0, sign), scale(m, sign=sign)
    data = base["normalize"](m)
    if data is None:
        return None
    normal, u, v = data
    if repeated:
        m = times(times(braid(u), m), braid(inv(u)))
        b = sum(m[0][1].values())
        u = power((1,), b)+u
        v = inv(u)
        normal = times(times(braid(power((1,), b)), m), braid(power((1,), -b)))
    assert base["integral"](normal) == [[1, 0], [0, 0]]
    value, slope = base["minus_one_jet"](add(trace(normal), mul(s, a)))
    assert abs(value) == 1
    e = value*slope
    return shift(a, -e), scale(normal, -e), u, v, repeated


def closing(i, j):
    return braid(power((2,), i)+power((1,), j))


def unbounded(a, m):
    """Return all passing pairs and the sign and exponent of det(M)/a."""
    c = det(m)
    if not c or trace(m) != add(one, c):
        return []
    ell = min(c)-min(a)
    for sign in (-1, 1):
        if c == shift(a, ell, sign):
            break
    else:
        return []
    out = []
    for i, j, b in pairs:
        g = closing(i, j)
        rest = sub(trace(g), {i+j: 1})
        assert rest == shift(s, 3*b, -(-1)**(b % 2))
        if trace(times(m, g)) == add({i+j: 1}, mul(c, rest)):
            out.append(dict(i=i, j=j, b=b, sign=sign, ell=ell))
    return out


def order(*polys):
    nonzero = [f for f in polys if f]
    assert nonzero
    r = 0
    while all(sum(c*powers["binomial"](k, r) for k, c in f.items()) == 0 for f in nonzero):
        r += 1
    return r


def bounds(a, m):
    exps = [k for row in m for f in row for k in f]
    d = max(exps)-min(exps)
    r = order(a, det(m))
    assert r
    return d, r, max(14, d, (50*d+22)//r)


def tilt_bound(m):
    """Order bound in the triangular case, including nonzero writhe offsets."""
    if m[0][0] != one or m[1][0]:
        return None
    c, b = m[1][1], m[0][1]
    tilt = sub(mul(sub(one, base["y"]), sub(one, c)), shift(b, 1))
    if not tilt:
        return None
    bound = order(tilt)
    slope = powers["jet"](tilt, 1)[1]
    for (u, _), e in base["offsets"](times(m, m)).items():
        if not e or not slope or e % slope or (e//slope) % 2 != u:
            continue
        i = e//slope
        f = mul(mul(sub(one, {i+e: 1}), base["den"]), sub(one, c))
        f = sub(f, shift(mul(sub({i: 1}, one), b), 1))
        if not f:
            return None
        bound = max(bound, order(f)-1)
    return bound


def fixed(a, m, n):
    """The five terms at n, with h split into two parity classes."""
    assert n > 0
    alpha, block = one, base["identity"]
    while n:
        if n % 2:
            alpha, block = mul(alpha, a), times(block, m)
        n //= 2
        if n:
            a, m = mul(a, a), times(m, m)
    four = base["trace_terms"](block)
    den2 = mul(base["den"], base["den"])
    # The target uses the exponent of the full trace, already normalized.
    table = base["offsets"](block, mul(s, alpha))
    ans = []
    for e in sorted(set(table.values())):
        terms = {u+(0,): f for u, f in four.items() if f}
        terms[1, 1, 0] = sub(four[1, 1], shift(den2, e))
        for d in (0, 1):
            terms[0, 0, -6] = shift(mul(mul(s, alpha), den2), -3*d, (-1)**d)
            for hit in loci["solve"](3, {k: v for k, v in terms.items() if v}):
                reduced = {}
                for slope, f in terms.items():
                    key = tuple(loci["dot"](slope, u) for u in hit["basis"])
                    base["tl"]["add_shift"](reduced.setdefault(key, {}), f,
                                            loci["dot"](slope, hit["origin"]))
                assert not any(reduced.values())
                i, j, k = hit["origin"]
                h = 2*k+d
                assert add(trace(times(block, closing(i, j))),
                           shift(mul(s, alpha), -3*h, (-1)**(h % 2))) == {i+j+e: 1}
                converted = {"origin": (i, j, h),
                             "basis": [(x, y, 2*z) for x, y, z in hit["basis"]]}
                ans.extend(base["parities"](converted, table, e))
    return ans


def analyze(a, m, n=None):
    if not a or sum(a.values()):
        raise ValueError("need a nonzero through coefficient vanishing at y=1")
    if n is not None and n < 1:
        raise ValueError("need positive n")
    data = normalize(a, m)
    out = dict(unbounded=[], N=0)
    if data is not None:
        a, m, u, v, repeated = data
        out.update(U=u, V=v, N=1, matrix_order="V R^i L^j Z^h U")
        if repeated:
            d, r, bound = bounds(a, m)
            out.update(D=d, r=r, N=bound, unbounded=unbounded(a, m))
            tilt = tilt_bound(m)
            if tilt is not None:
                assert not out["unbounded"]
                out.update(tilt_order=tilt, N=max(1, tilt//r))
            elif powers["local_test"](m)[0]:
                assert not out["unbounded"]
                out.update(local_prime=11, N=max(1, 4//r))
    if n is not None:
        if n <= out["N"]:
            out.update(n=n, lattices=fixed(a, m, n))
        else:
            hits = []
            for row in out["unbounded"]:
                v = row["ell"]*n
                if v % 3 == 0 and row["sign"]**(n % 2) == (-1)**((v//3) % 2):
                    hits.append(dict(origin=(row["i"], row["j"], -row["b"]-v//3), basis=[]))
            out.update(n=n, lattices=hits)
    return out


def cyclic_certificate(word):
    """Prove the group cyclic by two eliminations in the bridge presentation."""
    mul_free = base["tl"]["multiply"]
    def cyclic(w):
        while w and w[-1] == -w[0]:
            w = w[1:-1]
        return w
    x = three["meridians"](1, word)
    rels = [cyclic(mul_free(x[i], x[5-i])) for i in range(3)]
    short = min(rels, key=len)
    assert sum(abs(a) == 3 for a in short) == 1
    j = next(i for i, a in enumerate(short) if abs(a) == 3)
    rhs = short[j+1:]+short[:j]
    if short[j] > 0:
        rhs = inv(rhs)
    def reduce(w):
        return cyclic(mul_free(*(rhs if a == 3 else inv(rhs) if a == -3 else (a,)
                                 for a in w)))
    assert any(sorted(map(abs, reduce(w))) == [1, 2] for w in rels)


def self_test():
    points = ((2, 0, -1), (1, 1, -1), (-1, -3, 1), (-2, -2, 1))
    for g in ((2, 3), (2, 4, 3)):
        word = g+(1, 2)*6+inv(g)
        a, m = rational(1, word)
        out = analyze(a, m, 1)
        assert not out["unbounded"] and not out["U"] and not out["V"]
        delta_i = int(4 in g)
        lines = {h["origin"]: h["basis"] for h in out["lattices"] if h["basis"]}
        assert lines == {(delta_i, 0, 0): [(0, -1, 0)], (0, -1, 0): [(1, 0, 0)]}
        assert {h["origin"] for h in out["lattices"] if not h["basis"]} == {
            (i+delta_i, j, h) for i, j, h in points}
        for i, j, h in points:
            gap = power((2,), i+delta_i)+power((1,), j)+power((1, 2)*3, h)
            moves = word+gap[::-1]
            winding, writhe = three["oriented"](1, moves)
            alpha, b, _ = three["blocks"](1, moves, writhe)
            assert winding == 1 and add(b, mul(alpha, {1: 1, -1: 1})) == one
            if not delta_i:
                cyclic_certificate(moves)
        if g == (2, 3):
            assert out["N"] == out["tilt_order"] == 2
        else:
            assert out["N"] == 4 and out["local_prime"] == 11
        assert all(not analyze(a, m, n)["lattices"] for n in range(2, out["N"]+1))

    # A purely algebraic pair, not claimed to come from a tangle.
    a = mul({2: 1, 0: -1}, {2: 1, 0: -1})
    c = shift(a, 1, -1)
    m = [[one, mul(sub(one, c), {-1: 1, 0: -1})], [{}, c]]
    assert len(unbounded(a, m)) == 6
    assert len(analyze(a, m, 6000)["lattices"]) == 6
    assert not analyze(a, m, 6001)["lattices"]
    assert len(fixed(a, m, 6)) == 6


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--start", choices=three["names"], default="12")
    parser.add_argument("--power", type=int)
    parser.add_argument("moves", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        print(json.dumps(analyze(*rational(three["names"].index(args.start),
                                           tuple(args.moves)), args.power), indent=2))
