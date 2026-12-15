#!/usr/bin/env python3
"""Evaluate cycle graphs with a square on each edge and arbitrary signed twists.

Pass one triple n,p,q per base vertex in cyclic order. These are signed
half-lengths on the vertex and on its private copies on the previous and
next edges, respectively. See notes/jones-cycle-squares.md.
"""
import argparse
from pathlib import Path
from runpy import run_path

sq = run_path(str(Path(__file__).with_name("jones-square-detours.py")))
add, mul, shift = sq["add"], sq["mul"], sq["shift"]
one, loop = {0: 1}, {-1: 1, 0: 2, 1: 1}
link = add(loop, {0: -1})
middle = add(loop, {0: -2})
w = [[one, link], [one, {0: -1}]]


def diagram(triples):
    weights = [n for n, p, q in triples]
    word, _ = sq["detours"](weights, [list(range(len(weights)))])
    for i, (n, p, q) in enumerate(triples):
        weights.extend((triples[(i+1) % len(triples)][1], q))
    return sq["expand"](word, weights)


def matmul(a, b):
    return [[add(mul(row[0], x), mul(row[1], y)) for x, y in zip(*b)] for row in a]


def split(triples):
    """The two numerator summands in t, before division by D^r."""
    product = [[one, {}], [{}, one]]
    extra = middle
    for n, p, q in triples:
        last = shift(add(one, shift(middle, 2*n, 1)), 2*(p+q), 1)
        block = [[one, shift(link, 2*(q+n), 1)],
                 [{2*(p+n): 1}, last]]
        product = matmul(product, matmul(block, w))
        extra = mul(extra, {2*(p+q): 1, 2*(p+q+n): -1})
    for _ in range(len(triples)//2):
        extra = mul(extra, loop)
    return add(product[0][0], product[1][1]), extra


def convert(poly):
    return {i: (-v if i % 2 else v) for i, v in poly.items()}


def evaluate(triples):
    result = convert(add(*split(triples)))
    for _ in triples:
        result = sq["flow"]["divide_loop_squared"](result)
    return convert(result)


def local(n, p, q):
    """(input bit, output bit, half-weight, bonus) for each local choice."""
    return [(0, 0, 0, 0), (1, 0, p+n, 1), (0, 1, q+n, 1),
            (1, 1, p+q+max(n, 0), 1+int(n > 0))]


def endpoint(triples):
    """Contract double ties, then compute the highest score and signed multiplicity."""
    r = len(triples)
    extra = 2*sum(p+q+max(n, 0) for n, p, q in triples)+r//2+1
    active = [i for i, (n, p, q) in enumerate(triples) if not (n > 0 and p == q == -n)]
    removed = r-len(active)
    if removed == r:
        return dict(bound=r, coefficient=2, extra=extra, ties=[], removed=r)
    gain, bonus, tied = 0, 0, []
    paths = {(a, a): (0, 1) for a in range(2)}
    for j, i in enumerate(active):
        n, p, q = triples[i]
        run = (i-active[j-1]-1) % r
        choices = local(n, p, q)
        k = max(c[2] for c in choices)
        options = [c for c in choices if c[2] == k]
        if len(options) > 1 and k == 0:
            tied.append(i)
        gain += k
        bonus += options[0][3]
        new = {}
        for (start, prev), (score, count) in paths.items():
            for a, b, weight, inc in choices:
                degree = score+2*weight+inc-a*prev
                key = (start, b)
                contribution = -count if a*prev else count
                if not (a or prev):
                    contribution *= run+1
                if key not in new or new[key][0] < degree:
                    new[key] = (degree, contribution)
                elif new[key][0] == degree:
                    new[key] = (degree, new[key][1]+contribution)
        paths = new
    high = max(paths[a, a][0] for a in range(2))
    leading = sum(paths[a, a][1] for a in range(2) if paths[a, a][0] == high)
    if not tied:
        assert high >= 2*gain and leading != 0
        assert (leading > 0) == ((bonus-high) % 2 == 0)
    return dict(bound=high+removed, coefficient=leading, extra=extra, ties=tied, removed=removed)


def mirror(triples):
    return [(-n, -p, -q) for n, p, q in triples]


def self_test():
    samples = [[(1, -1, -1)]*4, [(1, 3, 5)]*4, [(1, -2, -2)]*4,
               [(1, -1, -1)]*3+[(-1, -1, -1)],
               [(1, -1, -1)]*3+[(1, 3, 4)],
               [(1, -1, -1), (2, -1, -3), (1, -2, -2), (1, -2, -2)],
               [(1, -1, -1), (-2, 4, 4), (3, -3, -3), (-1, 1, 1)],
               [(1, -1, -1), (-2, -1, -1), (2, -2, -2), (1, -2, -2)],
               [(3, -1, -1), (-4, 1, 1), (1, 1, -2), (-2, -1, 1)],
               [(1, 1, -1), (-1, 1, -1), (-1, 1, -3), (2, -3, -1)],
               [(2, -1, -3), (1, -2, -2), (1, -2, -2)]*2,
               [(1, 2, 1), (-3, 1, 2), (-1, -1, 2)]*2]
    for triples in samples:
        word, signs = diagram(triples)
        value = evaluate(triples)
        assert value == sq["contract"]["evaluate"](word, signs)[0]
        if len(triples) == 4:
            assert value == sq["flow"]["evaluate"](*sq["flow"]["binary_data"](word, signs))
        assert value != one
        assert evaluate(mirror(triples)) == {-i: v for i, v in value.items()}
        for direction in (triples, mirror(triples)):
            info = endpoint(direction)
            first, extra = split(direction)
            h = info["bound"]
            assert max(extra) == info["extra"]
            assert max(first) <= h and first.get(h, 0) == info["coefficient"]
            if not info["ties"] and info["coefficient"] == 1 and h == len(direction):
                assert first.get(h-1, 0) <= 2*h-2
    sharp = ([(1, 1, -1)]+[(1, -2, -2)]*4)*2
    assert endpoint(sharp) == dict(bound=10, coefficient=1, extra=-38, ties=[], removed=0)
    first, _ = split(sharp)
    assert first[10] == 1 and first[9] == 18
    value = evaluate(sharp)
    assert max(value) == 0 and value[0] == 1 and value[-1] == -2
    print("Verified the cycle transfer, both Laurent ends and signed twists against full sums.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--gauss", action="store_true")
    parser.add_argument("--ends", action="store_true", help="compute only the endpoint tests")
    parser.add_argument("triples", nargs="*")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    triples = [tuple(map(int, s.split(","))) for s in args.triples]
    if len(triples) < 4 or len(triples) % 2 or not all(len(t) == 3 and all(t) for t in triples):
        parser.error("use an even number of at least four triples n,p,q of nonzero half-lengths")
    if args.gauss:
        word, signs = diagram(triples)
        print(*((i+1)*signs[i] for i in word))
    elif args.ends:
        print(dict(top=endpoint(triples), bottom=endpoint(mirror(triples))))
    else:
        print(dict(sorted(evaluate(triples).items())))


if __name__ == "__main__":
    main()
