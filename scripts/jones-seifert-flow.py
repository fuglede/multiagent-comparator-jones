#!/usr/bin/env python3
"""Evaluate one knot from its binary interlacement form and signed totals.

The inputs after the width are the signed Artin generators of a braid.
Cost is exponential in the number of distinct nonzero crossing labels.
See notes/jones-seifert-flow.md.
"""

import argparse
from pathlib import Path
import runpy


tl = runpy.run_path(str(Path(__file__).with_name("jones-parallel-curvature.py")))
add, shift, mul = [tl["ops"][k] for k in ("add", "shift", "mul")]
one = {0: 1}
loop_squared = {-1: -1, 0: 2, 1: -1}  # variable X = -t


def gauss_word(width, braid):
    if width < 1:
        raise ValueError("use at least one strand")
    perm = list(range(width))
    arcs = [[] for _ in perm]
    for j, a in enumerate(braid):
        k = abs(a)-1
        if not 0 <= k < width-1:
            raise ValueError(f"invalid generator {a}")
        for i in perm[k:k+2]:
            arcs[i].append(j)
        perm[k], perm[k+1] = perm[k+1], perm[k]
    dest = [0]*width
    for i, j in enumerate(perm):
        dest[j] = i
    out, k = [], 0
    for j in range(width):
        out.extend(arcs[k])
        k = dest[k]
        if not k:
            if j+1 != width:
                raise ValueError("use a knot closure")
            break
    return out


def interlacement(word):
    rows = [0]*(len(word)//2)
    opened, active = {}, 0
    for j in word:
        if j in opened:
            active ^= 1 << j
            rows[j] = opened.pop(j) ^ active
        else:
            opened[j] = active
            active |= 1 << j
    return rows


def echelon(rows):
    """Independent row indices, then reduced rows indexed by pivot bit."""
    independent, basis = [], {}
    for j, x in enumerate(rows):
        for p, r in basis.items():
            if x >> p & 1:
                x ^= r
        if not x:
            continue
        p = x.bit_length()-1
        for k, r in basis.items():
            if r >> p & 1:
                basis[k] ^= x
        basis[p] = x
        independent.append(j)
    return independent, basis


def kernel(rows, width):
    _, pivots = echelon(rows)
    return [(1 << j) | sum(((x >> j) & 1) << p for p, x in pivots.items())
            for j in range(width) if j not in pivots]


def restrict(x, indices):
    return sum(((x >> k) & 1) << j for j, k in enumerate(indices))


def binary_data(word, signs):
    a = interlacement(word)
    basis, _ = echelon(a)
    omega = [restrict(a[j], basis) for j in basis]
    totals = {}
    for row, sign in zip(a, signs):
        label = restrict(row, basis)
        if label:
            totals[label] = totals.get(label, 0)+sign
            for j in range(len(omega)):
                if label >> j & 1:
                    omega[j] ^= label
    assert len(omega) % 2 == 0
    assert all(not (row >> j & 1) for j, row in enumerate(omega))
    return omega, totals


def apply(form, x):
    return sum(((x & row).bit_count() % 2) << j for j, row in enumerate(form))


def exponent(omega, excluded):
    basis = kernel(excluded, len(omega))
    rows = [apply(basis, apply(omega, x)) for x in basis]
    rank = len(echelon(rows)[0])
    assert rank % 2 == 0
    return len(basis)-rank//2


def divide_loop_squared(f):
    out = {}
    floor = min(f)+1
    while f:
        k = max(f)-1
        if k < floor:
            raise ValueError("remainder after division by loop squared")
        out[k] = -f[k+1]
        f = add(f, shift(loop_squared, k, f[k+1]))
    return out


def evaluate(omega, totals):
    """Return V(t), converting from X = -t at the end."""
    # A zero total forces the label into the included set.
    labels = [x for x in totals if totals[x]]
    powers = [one]
    for _ in omega:
        powers.append(mul(powers[-1], loop_squared))
    value = {}
    for mask in range(1 << len(labels)):
        excluded = [x for j, x in enumerate(labels) if mask >> j & 1]
        k = sum(totals.values())-sum(totals[x] for x in excluded)
        term = shift(powers[exponent(omega, excluded)], k)
        for x in excluded:
            term = add(term, shift(term, totals[x], -1))
        value = add(value, term)
    for _ in range(len(omega)//2):
        value = divide_loop_squared(value)
    return {k: -v if k % 2 else v for k, v in value.items()}


def from_braid(width, braid):
    data = binary_data(gauss_word(width, braid), [1 if x > 0 else -1 for x in braid])
    assert len(data[0]) == len(braid)+1-width
    return data


def simplify(width, braid):
    """Geometric erasures, with crossing names numbered from one.

    The input is an actual knot diagram. The signed-word moves need
    not make sense as isotopies for arbitrary nonplanar words.
    """
    word = gauss_word(width, braid)
    names = list(range(len(braid)))
    moves = []
    while True:
        rows = interlacement(word)
        rank = len(echelon(rows)[0])
        sign = [1 if braid[i] > 0 else -1 for i in names]
        seen, remove = {}, ()
        for i, row in enumerate(rows):
            if not row:
                remove = (i,)
                break
            if (row, -sign[i]) in seen:
                remove = (seen[row, -sign[i]], i)
                break
            seen[row, sign[i]] = i
        if not remove and rank == 2:
            singles = [i for i, a in enumerate(rows) if rows.count(a) == 1]
            for i in singles:
                for j in singles:
                    if sign[i] != sign[j]:
                        remove = (i, j)
                        break
                if remove:
                    break
        if not remove:
            return moves, rank, binary_data(word, sign)
        moves.append(tuple(names[i]+1 for i in remove))
        keep = [i for i in range(len(rows)) if i not in remove]
        relabel = {i: k for k, i in enumerate(keep)}
        names = [names[i] for i in keep]
        word = [relabel[i] for i in word if i in relabel]


def direct(width, braid):
    w = sum(1 if i > 0 else -1 for i in braid)
    f = shift(tl["closure"](braid, width), w, -1 if w % 2 else 1)
    assert all(not k % 2 for k in f)
    return {k//2: a for k, a in f.items()}


def self_test():
    for width, braid in [(1, []), (2, [1]), (2, [1]*3), (2, [1, -1]*2+[1]),
                         (3, [1, -2]*2), (3, [1, 2]*5), (4, [1, -2, 3]*3),
                         (4, [1, -2, 3, -3, 2, -1, 1, 2, 3])]:
        omega, totals = from_braid(width, braid)
        actual = direct(width, braid)
        assert evaluate(omega, totals) == actual
        moves, rank, rest = simplify(width, braid)
        assert evaluate(*rest) == actual
        if rank <= 2:
            assert (rank == 0) == (actual == one)
    # A noninterleaving opposite pair in the two repeated columns.
    assert simplify(3, [1, 2, -1, 2])[1] == 0
    # Formal genus-one identities of both parities.
    for a, b, c in [(1, -1, 11), (3, -5, 1), (0, 0, 14), (0, -4, 2)]:
        form = [2, 1] if a % 2 == 0 else [0, 0]
        expected = (sorted([a, b, c]) == sorted([a+b+c, -1, 1] if a % 2 else [a+b+c, 0, 0]))
        assert (evaluate(form, {1: a, 2: b, 3: c}) == one) == expected
    print("Seifert graph checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--simplify", action="store_true", help="erase before evaluating")
    parser.add_argument("braid", nargs="*", type=int)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.braid:
        if args.simplify:
            moves, rank, (form, totals) = simplify(args.braid[0], args.braid[1:])
            print("Crossings erased in order", moves)
            print("Remaining rank", rank)
        else:
            form, totals = from_braid(args.braid[0], args.braid[1:])
        print("Form rows as bit masks", form)
        print("Signed totals by bit mask", totals)
        print("Jones coefficients by t exponent", dict(sorted(evaluate(form, totals).items())))
    else:
        parser.print_help()
