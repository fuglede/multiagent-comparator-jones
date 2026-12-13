#!/usr/bin/env python3
"""All three-braid closures of a zero-through tangle with Jones one.

Supply a five-braid in execution order, with a cup on the input side
and a cap on the output side. Output braid factors use matrix order,
so the rightmost acts first. See notes/jones-zero-through-closures.md.
"""

import argparse
from itertools import product
from math import gcd
from pathlib import Path
import json
import runpy

here = Path(__file__).parent
three = runpy.run_path(str(here / "jones-periodic-three.py"))
tl = three["tl"]
loci = runpy.run_path(str(here / "jones-twist-loci.py"))
inv = tl["inverse"]
add, sub, mul, shift, one, delta = (
    three[k] for k in ("add", "sub", "times", "shift", "one", "delta"))

# As in Proofs/FiveStrandBigelowInsertion.lean. The order can also be
# reversed throughout, since the elementary matrices are G-symmetric.
psi1 = (-3, 2, 1, 1, 2, 4, 4, 4, 3, 2)
psi2 = (-4, 3, 2, -1, -1, 2, 1, 1, 2, 2, 1, 4, 4, 4, 4, 4)
half = inv(psi1) + (4,) + psi1
boundary = inv(psi2) + (4, 3, 2, 1, 1, 2, 3, 4) + psi2
bigelow = half + boundary + inv(half) + inv(boundary)
transport = psi1 + boundary + inv(psi1)


def strip(state, i):
    """Delete the cap at i,i+1 with i zero-based."""
    assert state[i] == i+1
    return tuple(a if a < i else a-2 for a in state[:i]+state[i+2:])


def block(word, cup, cap, pairs):
    """Insertion, braid, contraction. All entries use q = A^(-2)."""
    source = list(tl["states"](3, pairs))
    basis = list(tl["states"](5, pairs+1))
    steps = {}
    for i in set(map(abs, word)):
        dest = [tl["cap"](s, i-1) for s in basis]
        steps[i] = [basis.index(s) if s else None for s in dest]
    starts = {strip(s, cup-1): k for k, s in enumerate(basis) if s[cup-1] == cup}
    cols = []
    for state in source:
        v = {starts[state]: one}
        for letter in word:
            v = tl["advance"](v, steps[abs(letter)], 1 if letter > 0 else -1)
        out = [{} for _ in source]
        for k, poly in v.items():
            dest = tl["cap"](basis[k], cap-1)
            if dest is not None:
                j = source.index(strip(dest, cap-1))
                if dest == basis[k]:
                    poly = mul(delta, poly)
                out[j] = add(out[j], poly)
        cols.append(out)
    return list(map(list, zip(*cols)))


def tangle(word, cup, cap):
    through = block(word, cup, cap, 0)[0][0]
    return through, block(word, cup, cap, 1)


def convert(matrix):
    """Conjugate by diag(1,q^-1), remove common q parity, set y=-q^2."""
    rows = [[shift(f, i-j) for j, f in enumerate(row)] for i, row in enumerate(matrix)]
    parities = {k % 2 for row in rows for f in row for k in f}
    if not parities:
        return rows
    assert len(parities) == 1
    r = parities.pop()
    return [[{(k-r)//2: a*(-1)**(((k-r)//2) % 2) for k, a in f.items()}
             for f in row] for row in rows]


# From here on all polynomials use y.
y = {1: 1}
den = {0: -1, 1: 1}
identity = [[one, {}], [{}, one]]
generators = {1: [[y, one], [{}, one]], -1: [[{-1: 1}, {-1: -1}], [{}, one]],
              2: [[one, {}], [{1: -1}, y]], -2: [[one, {}], [one, {-1: 1}]]}


def times(u, v):
    return [[add(*(mul(u[i][k], v[k][j]) for k in (0, 1))) for j in (0, 1)]
            for i in (0, 1)]


def trace(m):
    return add(m[0][0], m[1][1])


def determinant(m):
    return sub(mul(m[0][0], m[1][1]), mul(m[0][1], m[1][0]))


def integral(m):
    return [[sum(f.values()) for f in row] for row in m]


def power(w, k):
    return w*k if k >= 0 else inv(w)*(-k)


def braid(w):
    out = identity
    for g in w:
        out = times(out, generators[g])
    return out


def normalize(m):
    """Compute U and V in B3 such that (U M V)(1) = E11."""
    (a, b), (c, d) = integral(m)
    assert a*d == b*c
    if gcd(a, b, c, d) != 1:
        return None
    x, z = (a, c) if a or c else (b, d)
    left = ()
    while z:
        k = x//z
        left += power((1,), -k)+(1, 2, 1)
        x, z = z, k*z-x
    left = left[::-1]
    m = times(braid(left), m)
    (x, z), bottom = integral(m)
    assert bottom == [0, 0] and gcd(x, z) == 1
    right = ()
    while z:
        k = x//z
        right += power((2,), k)+(1, 2, 1)
        x, z = -z, x-k*z
    if x < 0:
        right += (1, 2)*3
    m = times(m, braid(right))
    assert integral(m) == [[1, 0], [0, 0]]
    return m, left, right


def trace_terms(m):
    """Coefficients of (y-1)^2 tr(M R^i L^j), before subtracting the target."""
    # Coefficients in X=y^i, Y=y^j of (y-1)R^i and (y-1)L^j.
    r = [[[den, {}], [y, {}]], [[{}, {}], [{1: -1}, den]]]
    l = [[[{}, {0: -1}], [{}, den]], [[den, one], [{}, {}]]]
    return {(i, j): trace(times(times(m, r[i]), l[j]))
            for i in (0, 1) for j in (0, 1)}


def offsets(m, scalar=None):
    """Target exponent minus i+j, for all four orientation choices.

    The omitted writhe of the tangle can change when a cap is reversed.
    Adding two crossings on that cap preserves the internal orientations.
    """
    out = {}
    for i, j in product(range(2), repeat=2):
        extra = braid((2,)*i+(1,)*j)
        p = add(trace(times(m, extra)), scalar or {})
        v, d = minus_one_jet(p)
        assert abs(v) == 1
        out[i, j] = v*d-i-j
    return out


def parities(hit, table, exponent):
    """Intersect a solution lattice with the permitted parities of i,j."""
    origin, basis = hit["origin"], hit["basis"]
    pieces = []
    for bits in product(range(2), repeat=len(basis)):
        point = tuple(a+loci["dot"](bits, column) for a, column in
                      zip(origin, zip(*basis) if basis else [()]*len(origin), strict=True))
        if table[point[0] % 2, point[1] % 2] == exponent:
            pieces.append(dict(origin=point, basis=[tuple(2*x for x in u) for u in basis]))
    return [hit] if len(pieces) == 2**len(basis) else pieces


def equation(m, exponent=None):
    """Four Laurent coefficients of the complete two-power test."""
    if exponent is None:
        exponent = offsets(m)[0, 0]
    terms = trace_terms(m)
    terms[1, 1] = sub(terms[1, 1], shift(mul(den, den), exponent))
    return exponent, {s: f for s, f in terms.items() if f}


def solve(through, raw):
    if through:
        return {"result": "nonzero through coefficient", "through_q": through}
    m = convert(raw)
    out = {"through_q": {}, "matrix_at_one": integral(m),
           "nonzero_determinant": bool(determinant(m))}
    data = normalize(m)
    if data is None:
        return {**out, "result": "no primitive entry", "lattices": []}
    normal, left, right = data
    table = offsets(normal)
    hits = []
    for e in sorted(set(table.values())):
        _, terms = equation(normal, e)
        for hit in loci["solve"](2, terms):
            hits.extend(parities(hit, table, e))
    for h in hits:
        i, j = h["origin"]
        e = table[i % 2, j % 2]
        _, terms = equation(normal, e)
        reduced = {}
        for slope, f in terms.items():
            key = tuple(loci["dot"](slope, u) for u in h["basis"])
            tl["add_shift"](reduced.setdefault(key, {}), f, loci["dot"](slope, h["origin"]))
        assert not any(reduced.values())
        assert trace(times(normal, braid(power((2,), i)+power((1,), j)))) == {e+i+j: 1}
    return {**out, "result": "all completions", "trace_exponent": table[0, 0],
            "offsets_by_parity": {f"{i}{j}": v for (i, j), v in table.items()},
            "matrix_order": "V sigma2^i sigma1^j U (sigma1 sigma2)^(3k)",
            "U": left, "V": right, "lattices": hits}


def commutator(k, l):
    a, b = power(half, k), power(boundary, l)
    return a+b+inv(a)+inv(b)


def disjoint():
    return [(s, r) for s in range(1, 5) for r in range(1, 5) if abs(s-r) > 1]


def minus_one_jet(f):
    return tuple(sum(a*k**j*(-1)**(k % 2) for k, a in f.items()) for j in (0, 1))


def grid(cup, cap):
    """Clear the two commutator factors and interpolate in y^k and y^(2l)."""
    empty, base = tangle((), cup, cap)
    assert not empty
    base = convert(base)
    normal, left, right = normalize(base)
    assert len(set(offsets(normal).values())) == 1
    exponent, constant = equation(normal)
    assert not constant
    out = {}
    for k in (-1, 1):
        for l in (-1, 1):
            a, raw = tangle(commutator(k, l), cup, cap)
            assert not a
            m = convert(raw)
            # At y=1 the entries have degree <= 2 in each exponent.
            # k or l zero gives the remaining samples without calculation.
            assert integral(m) == integral(base)
            for x, z in zip(sum(m, []), sum(base, [])):
                assert minus_one_jet(x) == minus_one_jet(z)
            z, terms = equation(times(times(braid(left), m), braid(right)))
            assert z == exponent
            for slope, f in terms.items():
                # Divide by (1-y^-k)(1-y^(-2l)) with a common multiplier.
                f = mul(mul(f, sub(one, {k: 1})), sub(one, {2*l: 1}))
                # Lagrange numerator k*(X-y^-k) l*(Y-y^(-2l)).
                for i in (0, 1):
                    for j in (0, 1):
                        key = (i, 2*j)+slope
                        v = shift(f, k*(i-1)+2*l*(j-1), k*l*(-1)**(i+j))
                        out[key] = add(out.get(key, {}), v)
    return {s: f for s, f in out.items() if f}


def resultant(table):
    """Product over three seventh roots, eliminating the fourth algebraically."""
    root = 11
    modulus = (root**7-1)//(root-1)
    values = {s: sum(a*root**(k % 7) for k, a in f.items()) % modulus
              for s, f in table.items()}
    result = 1
    for k in range(7):
        for l in range(7):
            for i in range(7):
                coeffs = [0, 0]
                for (u, v, w, j), a in values.items():
                    coeffs[j] += a*root**((k*u+l*v+i*w) % 7)
                p, q = coeffs
                result = result*(p**7+q**7) % modulus
    return result


def direct_check(cup, cap, table, k, l, i, j):
    """Replay the cleared identity away from all four interpolation samples."""
    through, raw = tangle(commutator(k, l), cup, cap)
    assert not through
    _, left, right = normalize(convert(tangle((), cup, cap)[1]))
    m = times(times(braid(left), convert(raw)), braid(right))
    exponent, _ = equation(m)
    t = trace(times(m, braid(power((2,), i)+power((1,), j))))
    diff = mul(mul(den, den), sub(t, {exponent+i+j: 1}))
    evaluated = {}
    for slope, f in table.items():
        tl["add_shift"](evaluated, f, loci["dot"](slope, (k, l, i, j)))
    for r, h in ((1, k), (2, l)):
        diff = mul(mul(mul(diff, {r: 1, -r: -1}), sub(one, {r: 1})), sub(one, {-r: 1}))
        evaluated = mul(evaluated, sub(one, {-r*h: 1}))
    assert diff and diff == evaluated


def certificate():
    expected = {(1, 3): 100663, (1, 4): 1214578, (2, 4): 1214578,
                (3, 1): 1127632, (4, 1): 186276, (4, 2): 186276}
    # The commutator acts trivially on the one-pair block. This checks
    # every column, even without the output cap.
    for i, initial in enumerate(tl["states"](5, 1)):
        assert initial[i] == i+1
        for word in ((), bigelow):
            basis = list(tl["states"](5, 1))
            v = {i: one}
            for c in word:
                dest = [tl["cap"](s, abs(c)-1) for s in basis]
                step = [basis.index(s) if s else None for s in dest]
                v = tl["advance"](v, step, 1 if c > 0 else -1)
            assert {j: f for j, f in v.items() if f} == {i: one}
    for s, r in disjoint():
        table = grid(s, r)
        value = resultant(table)
        assert value == expected[s, r] != 0
        direct_check(s, r, table, 2, -2, -3, 2)
        print(f"cup {s}, cap {r}: residue {value}")


def self_test():
    assert times(generators[1], generators[-1]) == identity
    assert braid((1, 2, 1)) == braid((2, 1, 2))
    for s, r in disjoint():
        assert solve(*tangle((), s, r))["lattices"] == [
            {"origin": (0, 0), "basis": [(1, 0), (0, 1)]}]
        result = solve(*tangle(bigelow, s, r))
        assert not result["lattices"] and result["nonzero_determinant"]
    for s, r in ((4, 1), (4, 2), (1, 4), (2, 4)):
        result = solve(*tangle(transport, s, r))
        assert not result["lattices"] and result["nonzero_determinant"]
    assert tangle((), 1, 2)[0] == one
    assert tangle((), 1, 1)[0] == delta
    # Nontrivial Smith reductions of a crossingless tangle with exterior braids.
    p = convert(tangle((), 1, 4)[1])
    v = times(times(braid((-2, 1, 2, 2)), p), braid((-1, 2, 1, -2, -1)))
    normal, _, _ = normalize(v)
    assert not equation(normal)[1]
    certificate()
    print("All zero-through closure tests passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cup", type=int, default=1, choices=range(1, 5))
    parser.add_argument("--cap", type=int, default=4, choices=range(1, 5))
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--certificate", action="store_true")
    parser.add_argument("--bigelow", action="store_true")
    parser.add_argument("word", type=int, nargs="*")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks execute")
    if args.self_test:
        return self_test()
    if args.certificate:
        return certificate()
    if args.bigelow and args.word:
        parser.error("specify either --bigelow or a five-braid")
    word = bigelow if args.bigelow else tuple(args.word)
    if any(not 1 <= abs(i) <= 4 for i in word):
        parser.error("expected a signed five-braid")
    print(json.dumps(solve(*tangle(word, args.cup, args.cap)), indent=2))


if __name__ == "__main__":
    main()
