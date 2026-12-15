#!/usr/bin/env python3
"""Check directed path lengths for the Jones polynomial of a cycle of squares.

Inputs are cyclic triples n,p,q of nonzero signed half-lengths.
See notes/jones-cycle-arcs.md. No crossing or twist search is needed.
"""
import argparse
from math import prod, factorial
from pathlib import Path
from runpy import run_path

cycle = run_path(str(Path(__file__).with_name("jones-cycle-squares.py")))
add, mul, shift = cycle["add"], cycle["mul"], cycle["shift"]
one, loop, link = cycle["one"], cycle["loop"], cycle["link"]


def nearest(triples):
    """Minimum positive distance, including a full circuit for a self-return."""
    r, end, best, pairs = len(triples), None, len(triples)+1, []
    for pos in reversed(range(2*r)):
        i = pos % r
        n, p, q = triples[i]
        if pos < r and n+q and end is not None:
            if end-pos < best:
                best, pairs = end-pos, []
            if end-pos == best:
                pairs.append((i, end % r))
        if n+p:
            end = pos
    return best, pairs[::-1]


def analyze(triples):
    r = len(triples)
    d, pairs = nearest(triples)
    n = [x for x, p, q in triples]
    a = [x+p for x, p, q in triples]
    b = [x+q for x, p, q in triples]
    degree, coeff = r, (2**r+2)*prod(n)
    if d < r:
        if d < r-1:
            degree, coeff = d+1, 0
        for i, j in pairs:
            interior = prod(n[(i+k) % r] for k in range(1, d))
            coeff -= 3*2**(d-1)*b[i]*a[j]*interior
    return dict(pairs=pairs, distance=min(d, r) if pairs else None,
                degree=degree, coefficient=coeff,
                result="Jones differs from one" if coeff or 2*d >= r else "inconclusive")


def family(k):
    """Order k+1 at one, determinant one, at most 12*k+8 crossings."""
    if k < 2:
        raise ValueError("use k at least two")
    triples = [(1, -1, -1)]*(2*k)
    triples[0] = (1, -2, -2)
    triples[k] = (1, -2, -2) if k % 2 else (1, -1, 1)
    return triples


def difference(k):
    return add(one, {2*k: -1})


def normalized_parts(t):
    """D times lambda, and D times each diagonal return."""
    n, p, q = t
    lam = shift(mul(difference(n), add(one, shift(link, 2*n, 1))), 2*(p+q), -1)
    return lam, add(lam, turn(t, t))


def turn(i, j):
    return shift(mul(link, mul(difference(i[0]+i[2]), difference(j[0]+j[1]))), 0, -1)


def two_vertices(triples, i, j):
    """Numerator A-D^r with every deviation confined to i,j."""
    r = len(triples)
    lams, returns = zip(*(normalized_parts(t) for t in triples))
    first = mul(returns[i], returns[j])
    for k in range(r):
        if k not in (i, j):
            assert lams[k] == returns[k]
            first = mul(first, lams[k])
    for a, b in [(i, j), (j, i)]:
        path = turn(triples[a], triples[b])
        offset = (b-a) % r
        for k in range(1, offset):
            path = mul(path, lams[(a+k) % r])
        for _ in range(r-offset):
            path = mul(path, loop)
        first = add(first, path)
    return first


def self_test():
    def compare(triples, ends=None):
        value = cycle["evaluate"](triples)
        assert value != one
        info = analyze(triples)
        k = info["degree"]
        for j in range(1, k+1):
            want = factorial(k)*info["coefficient"] if j == k else 0
            assert sum(v*t**j for t, v in value.items()) == want
        if ends:
            main, _ = cycle["split"](triples)
            want = one
            for _ in triples:
                want = mul(want, loop)
            assert main == add(want, two_vertices(triples, *ends))
        return value

    empty = (1, -1, -1)
    compare([empty]*4)
    compare([(1, -1, 2)]+[empty]*5)
    compare([(1, 2, 1)]+[empty]*5)
    compare([(1, 2, 1), (3, -1, -3), (2, 1, 3), (-1, 1, -3)])
    # Opposite shortest paths cancel to first order. The extra tie is at vertex 0.
    opp = [(-2, 1, -1), empty, (1, -2, 2), empty]
    assert analyze(opp)["coefficient"] == 0
    compare(opp, (0, 2))
    for k in (2, 3, 4, 6):
        # Opposite interior products and two ties in the same direction.
        t = [empty]*(2*k)
        t[0] = t[k] = (-2, 1, -1)
        t[-1] = (-1, 1, 1)
        assert analyze(t)["coefficient"] == 0
        compare(t, (0, k))
        assert cycle["endpoint"](t)["coefficient"] == k-2
        if k == 2:
            assert cycle["endpoint"](cycle["mirror"](t))["coefficient"] != 0
    # Distance r-1, fourth moment zero. Compare the next jet and the determinant.
    for x, y in [(1, 1), (-1, -1), (1, -1)]:
        for a, b, u, v, w in [(2, 1, 1, 3, 3), (4, 1, 3, 2, 5), (2, 3, 1, 9, -1)]:
            t = [(a, w-a, u-a), (x, -x, -x), (y, -y, -y), (b, v-b, -b)]
            assert analyze(t)["coefficient"] == 0
            value = compare(t, (0, 3))
            delta = a*a-u*w
            det = 256*x*x*y*y*delta*b*b-32*a*b*x*y-64*u*v*x*x*y*y
            assert sum((-1 if i % 2 else 1)*c for i, c in value.items()) == 1+det
            jet = 3*x*y*(a*b*(6*(u+v)+12*w-18*a-10*b-x-y)+8*delta*b)
            assert sum(i**5*c for i, c in value.items()) == factorial(5)*jet
            if (a, b, u, v, w, x, y) == (2, 1, 1, 3, 3, 1, 1):
                assert det == 0 and jet == 96
    lift = cycle["sq"]["lift"]
    for k in (2, 3, 4, 5, 6, 9, 10):
        triples = family(k)
        value = compare(triples, (0, k))
        assert analyze(triples)["coefficient"] == 3*(-2)**k
        word, signs = cycle["diagram"](triples)
        assert len(signs) == 12*k+4+4*(k % 2)
        assert lift["minus_one"](value) == 1
        assert lift["determinant"](lift["matrix"](*lift["lift"](word, signs))) == 1
    print("Verified shortest paths, opposite cancellations, fifth moments and the determinant-one family.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--family", type=int, metavar="K")
    parser.add_argument("--gauss", action="store_true")
    parser.add_argument("triples", nargs="*")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.family is not None:
        if args.family < 2 or args.triples:
            parser.error("use --family with K at least two and no other weights")
        triples = family(args.family)
    else:
        triples = [tuple(map(int, s.split(","))) for s in args.triples]
    if len(triples) < 4 or len(triples) % 2 or not all(len(t) == 3 and all(t) for t in triples):
        parser.error("use an even number of at least four triples n,p,q of nonzero half-lengths")
    if args.gauss:
        word, signs = cycle["diagram"](triples)
        print(*((i+1)*signs[i] for i in word))
    else:
        print(analyze(triples))


if __name__ == "__main__":
    main()
