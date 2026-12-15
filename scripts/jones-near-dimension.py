#!/usr/bin/env python3
"""Restrictions on spanning constant Jones families in any diagram.

Use signed braid letters after a width, or a signed Gauss word (--gauss).
Optional --directions is a JSON list of full twist vectors in crossing
order. Assumes a classical knot. See notes/jones-near-dimension.md.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
from runpy import run_path

flow = run_path(str(Path(__file__).with_name("jones-seifert-flow.py")))


def rank(rows):
    return len(flow["echelon"](rows)[0])


def nilpotent(rows):
    """Repeatedly square, stopping at an exponent at least the matrix size."""
    exponent = 1
    while exponent < len(rows):
        rows = [flow["apply"](rows, row) for row in rows]  # symmetric matrix
        exponent *= 2
    return not any(rows)


def saturation(directions):
    """A rational row basis with odd denominators, independent modulo two."""
    basis = {}
    for direction in directions:
        row = list(map(Fraction, direction))
        for p, vec in basis.items():
            row = [x-row[p]*y for x, y in zip(row, vec)]
        if not any(row):
            continue
        while all(x.numerator % 2 == 0 for x in row):
            row = [x/2 for x in row]
        p = next(j for j, x in enumerate(row) if x.numerator % 2)
        basis[p] = [x/row[p] for x in row]
    assert all(x.denominator % 2 for vec in basis.values() for x in vec)
    return [sum((x.numerator % 2) << j for j, x in enumerate(vec)) for vec in basis.values()]


def reliability_factors(labels, directions=None):
    """Split the column system by fundamental cycles and check each factor."""
    rows = [flow["apply"](labels, 1 << j) for j in range(max(labels).bit_length())]
    cycles = flow["kernel"](rows, len(labels))
    groups = [{i} for i in range(len(labels))]
    for cycle in cycles:
        support = {i for i in range(len(labels)) if cycle >> i & 1}
        merged = set().union(*(s for s in groups if s & support))
        groups = [s for s in groups if not s & support]+[merged]
    factors = []
    for group in groups:
        ids = sorted(group)
        code = [flow["restrict"](cycle, ids) for cycle in cycles]
        code = [word for word in code if word]
        r = len(ids)-len(code)
        data = dict(rank=r, cycle_rank=len(code))
        if directions is not None:
            local = saturation([[d[i] for i in ids] for d in directions])
            data["missing"] = rank(code+local)-len(local)
        if r <= 4:
            data["test"] = "rank at most four"
        elif len(code) <= 2:
            data["test"] = "series-parallel by cycle rank"
        elif directions is not None and data["missing"] <= 1:
            data["test"] = "cycle hyperplane"
        else:
            data["test"] = "inconclusive"
        factors.append(data)
    return sorted(factors, key=lambda x: (x["rank"], x["cycle_rank"]))

def check(rows, directions=None):
    if any(row.bit_count() % 2 for row in rows):
        raise ValueError("the rows of a classical knot have even weight")
    c = len(rows)
    g = rank(rows)//2
    if g == 0:
        return dict(genus=0, result="unknot by erasure")
    reps = list(dict.fromkeys(row for row in rows if row))
    n = len(reps)
    factors = reliability_factors(reps)
    nil = nilpotent(rows)
    circles = 1+c-rank([row ^ (1 << i) for i, row in enumerate(rows)])
    info = dict(crossings=c, labels=n, genus=g, opposite_circles=circles,
                block_ranks=[f["rank"] for f in factors], factors=factors, nilpotent=nil)
    if all(f["test"] != "inconclusive" for f in factors):
        info["spanning_families"] = "excluded in every dimension"
    else:
        info["spanning_families"] = f"codimension at least {g+3} among moving totals"
    if directions is None:
        return info
    if not isinstance(directions, list) or not all(
            isinstance(d, list) and len(d) == c and all(type(x) is int for x in d)
            for d in directions):
        raise ValueError("expected a JSON list of integer directions, one entry per site")
    groups = [[i for i, r in enumerate(rows) if r == a] for a in reps]
    proj = [[sum(d[i] for i in group) for group in groups] for d in directions]
    active = [i for i in range(n) if any(d[i] for d in proj)]
    codim = c-len(saturation(directions))
    label_basis = saturation(proj)
    info.update(codimension=codim, moving=len(active), projected_dimension=len(label_basis))
    if rank([reps[i] for i in active]) < 2*g:
        return dict(info, result="moving labels do not span")
    moving = reliability_factors([reps[i] for i in active],
                                 [[d[i] for i in active] for d in proj])
    indices = [group[0] for group in groups]
    projected = [flow["restrict"](row, indices) for row in reps]
    patterns = [flow["apply"](label_basis, row) for row in projected]
    k = rank(patterns)
    h = len({patterns[i] for i in active}-{0})
    b = len(active)-len(label_basis)
    missing = b+k-2*g
    info.update(k=k, h=h, moving_codimension=b, missing_cycle_dimensions=missing,
                moving_factors=moving)
    reasons = []
    if all(f["test"] != "inconclusive" for f in moving):
        reasons.append("all moving reliability factors are nonzero")
    if k > g or h >= b:
        reasons.append("isotropy or the strict bound on distinct nonzero restrictions fails")
    if missing <= 1:
        reasons.append("directions miss at most one dimension of the binary cycle space")
    if b < g+3:
        reasons.append("too few equations among the moving totals")
    if k == g and b < h+3:
        reasons.append("maximal parity rank requires three further equations")
    parity = sum((len(group) % 2) << i for i, group in enumerate(groups))
    if not nil and rank(label_basis+[parity]) == len(label_basis):
        reasons.append("the original interlacement matrix must be nilpotent modulo two")
    info.update(reasons=reasons, result="Jones polynomial varies" if reasons else "inconclusive")
    return info


def self_test():
    assert set(saturation([[2, 2, 0], [3, 3, 16]])) == {3, 4}
    assert rank(saturation([[3, 3, 16], [6, 6, 32], [8, 8, 0]])) == 2

    # Two copies of K4 with two edges subdivided. In each factor the
    # directions span a cycle hyperplane, with the parameters shared.
    labels = [1, 2, 4, 3, 8, 13, 16, 22]
    copy = [v << 5 for v in labels]
    a = [1, 1, 0, 1, 0, 0, 0, 0]
    b = [1, 0, 1, 0, 1, 1, 0, 0]
    d = [2, 2, 2, 2, 2, 2, 2, 4]
    factors = reliability_factors(labels+copy, [a+a, b+b, d+d])
    assert factors == [dict(rank=5, cycle_rank=3, missing=1, test="cycle hyperplane")]*2
    assert reliability_factors(labels, [d])[0]["test"] == "inconclusive"

    # The distance bound for sign cancellations can attain equality.
    # T = 1+4 over F_2. The frequencies are (u,u,v,-v).
    fibers = {}
    for d in range(8):
        x = tuple((-1)**((d & i).bit_count()) for i in [1, 2, 4, 7])
        fibers.setdefault((x[0]+x[1], x[2]-x[3]), []).append(x)
    assert len(fibers) == 4
    for x, y in fibers.values():
        assert x[0]*x[2] == -y[0]*y[2]
        assert sum(a != b for a, b in zip(x, y)) == 2

    def example(n, braid, directions=None):
        word = flow["gauss_word"](n, braid)
        rows = flow["interlacement"](word)
        data = check(rows, directions)
        omega, totals = flow["binary_data"](word, [1 if i > 0 else -1 for i in braid])
        assert data["opposite_circles"] == len(omega)+1-rank(omega)
        assert sum(data["block_ranks"]) == len(omega)
        if directions and data.get("result") == "Jones polynomial varies" and len(braid) <= 8:
            base = flow["evaluate"](omega, totals)
            assert any(flow["evaluate"](*flow["binary_data"](
                word, [(1 if b > 0 else -1)+2*a for b, a in zip(braid, d)])) != base
                       for d in directions)
        return data

    one = example(2, [1]*3, [[1]*3])
    assert one["k"] == one["h"] == 0 and not one["nilpotent"]
    assert one["missing_cycle_dimensions"] == 0
    hyperplane = example(2, [1]*3, [[1, 2, 1]])
    assert hyperplane["missing_cycle_dimensions"] == 1
    assert any("cycle space" in s for s in hyperplane["reasons"])
    two = example(3, [1, 2, -1, 2], [[2, 2, 0, 0]])
    assert two["k"] == two["h"] == 1 and two["nilpotent"]
    assert any("maximal parity" in s for s in two["reasons"])
    lower = example(5, [1, 2, 1, -3, -2, 4, -3, 4],
                    [[1, 0, 0, -1, 0, 1, 0, 0]])
    assert lower["result"] == "moving labels do not span"
    # One opposite circle need not imply nilpotence.
    wide = example(3, [1, 2]*7, [[1]*14]+[[int(i == j) for i in range(14)] for j in range(6)])
    assert wide["block_ranks"] == [6, 6] and wide["opposite_circles"] == 1
    assert wide["spanning_families"] == "excluded in every dimension"
    assert not wide["nilpotent"] and any("nilpotent" in s for s in wide["reasons"])
    print("Verified saturation, parity ranks, opposite circles and spanning obstructions.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--gauss", action="store_true")
    parser.add_argument("--directions", help="JSON list of integer twist vectors")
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
            if sorted(word) != [i for i in range(len(word)//2) for _ in range(2)]:
                raise ValueError("use consecutive nonzero names occurring twice")
        else:
            width, *braid = args.diagram
            word = flow["gauss_word"](width, braid)
        directions = json.loads(args.directions) if args.directions else None
        print(json.dumps(check(flow["interlacement"](word), directions), indent=2))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
