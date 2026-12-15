#!/usr/bin/env python3
"""Check equality in the genus bound for a constant Jones twist family.

Use a knot braid or a signed Gauss word of a classical knot. Sites are
numbered from one. Give a deletion order by one representative per step,
or test a JSON list of full twist directions at the given signed lengths.
See notes/jones-maximal-dimension.md.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
from runpy import run_path

flow = run_path(str(Path(__file__).with_name("jones-seifert-flow.py")))


def binary_rank(rows, keep):
    mask = sum(1 << i for i in keep)
    return len(flow["echelon"]([rows[i] & mask for i in keep])[0])


def available(rows, keep):
    """The classes one can delete with a rank drop of two."""
    mask = sum(1 << i for i in keep)
    classes = {}
    for i in sorted(keep):
        row = rows[i] & mask
        if row:
            classes.setdefault(row, []).append(i)
    rank = binary_rank(rows, keep)
    return [group for group in classes.values()
            if binary_rank(rows, keep.difference(group)) == rank-2]


def sequence(rows, lengths, order):
    """Check a specified order or prefix. A failed prefix says nothing about other orders."""
    keep = set(range(len(rows)))
    genus = binary_rank(rows, keep)//2
    groups = []
    for site in order:
        group = next((g for g in available(rows, keep) if site in g), None)
        if group is None:
            raise ValueError(f"site {site+1} cannot be deleted here with rank drop two")
        assert len(group) % 2 == 0
        groups.append(group)
        keep.difference_update(group)
    info = dict(genus=genus, zero_sums=[[i+1 for i in g] for g in groups])
    if len(groups) == genus:
        info.update(dimension=len(rows)-genus, free=[i+1 for i in sorted(keep)],
                    base_in_family=all(sum(lengths[i] for i in g) == 0 for g in groups),
                    result="every member is an unknot")
    else:
        moves = available(rows, keep)
        info.update(next_groups=[[i+1 for i in g] for g in moves],
                    result="incomplete sequence" if moves else "no completion of this prefix")
    return info


def quotient(coords, directions):
    """Images of the sites modulo the rational direction space."""
    if any(len(row) != coords for row in directions):
        raise ValueError("use one integer entry per crossing for each direction")
    basis = {}
    for d in directions:
        row = list(map(Fraction, d))
        for p, vec in basis.items():
            row = [x-row[p]*y for x, y in zip(row, vec)]
        p = next((i for i, x in enumerate(row) if x), None)
        if p is None:
            continue
        row = [x/row[p] for x in row]
        for j, vec in basis.items():
            basis[j] = [x-vec[p]*y for x, y in zip(vec, row)]
        basis[p] = row
    free = [j for j in range(coords) if j not in basis]
    return [tuple(-basis[i][j] if i in basis else int(i == j) for j in free)
            for i in range(coords)]


def family(rows, lengths, directions):
    """Decide constancy on any proposed family of dimension at least c-g."""
    n = len(rows)
    g = binary_rank(rows, set(range(n)))//2
    images = quotient(n, directions)
    codim = len(images[0]) if n else 0
    if codim > g:
        raise ValueError("this test needs dimension at least c-g")
    fail = dict(genus=g, dimension=n-codim, result="Jones polynomial varies")
    classes = {}
    for i, col in enumerate(images):
        if any(col):
            classes.setdefault(col, []).append(i)
    groups = list(classes.values())
    if codim != g or len(groups) != g or any(sum(lengths[i] for i in q) for q in groups):
        return fail
    keep, order = set(range(n)), []
    while groups:
        moves = available(rows, keep)
        group = next((q for q in groups if q in moves), None)
        if group is None:
            return fail
        order.append(group[0])
        groups.remove(group)
        keep.difference_update(group)
    return sequence(rows, lengths, order)


def self_test():
    def poly(word, lengths):
        return flow["evaluate"](*flow["binary_data"](word, lengths))

    def test(width, braid):
        word = flow["gauss_word"](width, braid)
        rows = flow["interlacement"](word)
        m = [1 if i > 0 else -1 for i in braid]
        assert poly(word, m) == flow["direct"](width, braid)
        # Compare (2) and (6) to actual Jones evaluations under two twists.
        u = [(-1)**i*(i % 3) for i in range(len(rows))]
        v = [int(i % 3 != 1) for i in range(len(rows))]
        polynomials = [poly(word, [x+2*(a*s+b*t) for x, s, t in zip(m, u, v)])
                       for a, b in [(0, 0), (1, 0), (0, 1), (1, 1)]]
        signs = [sum(x*(-1)**((k//2) % 2) for k, x in p.items() if k % 2 == 0) for p in polynomials]
        assert all(abs(s) == 1 for s in signs)
        pairing = sum(u[i]*v[j] for i, row in enumerate(rows)
                      for j in range(len(rows)) if row >> j & 1)
        assert signs[0]*signs[1]*signs[2]*signs[3] == (-1)**(pairing % 2)
        second = [sum(k*k*x for k, x in p.items()) for p in polynomials]
        assert second[3]-second[2]-second[1]+second[0] == -6*pairing
        return word, rows, m

    _, rows, m = test(2, [1, 1, -1])
    assert not available(rows, set(range(3)))
    assert family(rows, m, [[1, 0, 0], [0, 1, -1]])["result"] == "Jones polynomial varies"
    _, rows, m = test(3, [1, 2, -1, 2])
    assert sequence(rows, m, [0])["base_in_family"]
    assert not sequence(rows, m, [1])["base_in_family"]
    assert family(rows, m, [[2, 0, -2, 1], [1, 1, -1, 0], [0, 0, 0, 3]])["free"] == [2, 4]
    word, rows, m = test(5, [1, 2, 1, -3, -2, 4, -3, 4])
    result = sequence(rows, m, [1, 0])
    assert result["zero_sums"] == [[2, 5], [1, 3, 4, 7]]
    dirs = [[int(i == p)-int(i == q) for i in range(8)]
            for p, q in [(1, 4), (0, 2), (0, 3), (0, 6), (5, -1), (7, -1)]]
    checked = family(rows, m, dirs)
    assert checked == result and result["base_in_family"] and result["dimension"] == 6
    for d in dirs+[[sum(c*x for c, x in enumerate(col)) for col in zip(*dirs)]]:
        assert poly(word, [x+2*y for x, y in zip(m, d)]) == {0: 1}
    bad = [3]+m[1:]
    assert family(rows, bad, dirs)["result"] == "Jones polynomial varies"
    assert family(rows, m, dirs+[[1]+[0]*7])["result"] == "Jones polynomial varies"
    test(4, [1, -2, 3]*3)
    assert family([0], [1], [[1]])["free"] == [1]
    print("Verified the moment, twist signs and maximal-dimension test on knot diagrams.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--gauss", action="store_true")
    parser.add_argument("--lengths", help="comma-separated odd signed lengths")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--order", help="comma-separated one-based sites, one per deletion")
    mode.add_argument("--directions", help="JSON list of integer twist directions")
    parser.add_argument("diagram", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if not args.diagram:
        parser.print_help()
        return
    try:
        if args.gauss:
            word = [abs(x)-1 for x in args.diagram]
            n = len(word)//2
            if sorted(word) != [i for i in range(n) for _ in range(2)]:
                raise ValueError("use consecutive nonzero names occurring twice")
            lengths = [1 if args.diagram[word.index(i)] > 0 else -1 for i in range(n)]
            if any(lengths[i]*x < 0 for i, x in zip(word, args.diagram)):
                raise ValueError("both visits need the same sign")
        else:
            width, *braid = args.diagram
            word = flow["gauss_word"](width, braid)
            lengths = [1 if x > 0 else -1 for x in braid]
        rows = flow["interlacement"](word)
        if args.lengths:
            lengths = [int(x) for x in args.lengths.split(",")]
            if len(lengths) != len(rows) or any(x % 2 == 0 for x in lengths):
                raise ValueError("need one odd signed length per site")
        if args.directions:
            directions = json.loads(args.directions)
            if not isinstance(directions, list) or not all(
                    isinstance(d, list) and all(type(x) is int for x in d) for d in directions):
                raise ValueError("use a JSON array of integer vectors")
            data = family(rows, lengths, directions)
        else:
            order = [int(x)-1 for x in args.order.split(",")] if args.order else []
            data = sequence(rows, lengths, order)
        print(json.dumps(data, indent=2))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
