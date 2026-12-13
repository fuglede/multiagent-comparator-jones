#!/usr/bin/env python3
"""Normalize one determinant-one knot to a braid acting trivially on Fox colors.

Use signed generator indices in execution order. With --braid m take
the ordinary closure of an m-braid. With --bridges m act on the first
2m-1 ends of (12)(34)..., then close against (23)(45)...(2m,1).
See notes/jones-torelli.md. No decomposition in Torelli generators
is required for the normalization.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import runpy

rational = runpy.run_path(str(Path(__file__).with_name("jones-rational-kernel.py")))
inv, perm = rational["inverse"], rational["tl"]["permutation"]


def transpose(mat):
    return [list(row) for row in zip(*mat)]


def product(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def determinant_inverse(mat):
    """Return the determinant and, only in the unimodular case, the inverse."""
    n = len(mat)
    data = [list(map(Fraction, r+v)) for r, v in zip(mat, eye(n))]
    det = Fraction(1)
    for i in range(n):
        pos = next((j for j in range(i, n) if data[j][i]), None)
        if pos is None:
            return 0, None
        if pos != i:
            data[pos], data[i] = data[i], data[pos]
            det = -det
        p = data[i][i]
        det *= p
        data[i] = [x/p for x in data[i]]
        for j in range(n):
            if i != j:
                c = data[j][i]
                data[j] = [x-c*y for x, y in zip(data[j], data[i])]
    assert det.denominator == 1
    if abs(det) != 1:
        return int(det), None
    assert all(x.denominator == 1 for row in data for x in row)
    return int(det), [[int(x) for x in row[n:]] for row in data]


def fox(g, word):
    """The columns are images, with odd f_i first, then even f_i."""
    rows = eye(2*g)
    zero = [0]*(2*g)
    for x in word:
        i = abs(x)-1
        left = rows[i-1] if i else zero
        right = rows[i+1] if i+1 < 2*g else zero
        s = 1 if x > 0 else -1
        rows[i] = [a+s*(b-c) for a, b, c in zip(rows[i], right, left)]
    order = list(range(0, 2*g, 2))+list(range(1, 2*g, 2))
    return [[rows[i][j] for j in order] for i in order]


def flatten(first, last):
    """Take a nested matching on the indicated interval to adjacent pairs."""
    word = []
    for left in range(first, last, 2):
        for i in range((left+last)//2-1, left-1, -1):
            word.extend((i, i+1))
    return tuple(word)


def from_braid(m, word):
    return inv(flatten(1, 2*m)) + word + flatten(2, 2*m-1)


def arrange(first, pairs, order):
    """Move adjacent pairs to the given order, optionally swapping ends."""
    labels = [x for x in pairs]
    word = []
    for i, x in enumerate(order):
        j = next(j for j in range(i, len(labels)) if x in labels[j])
        while j > i:
            a = first+2*(j-1)
            word.extend((a+1, a, a+2, a+1))
            labels[j-1], labels[j] = labels[j], labels[j-1]
            j -= 1
        if labels[i][0] != x:
            word.append(first+2*i)
    return tuple(word)


def align(m, word):
    """Use the two pairing stabilizers to obtain a pure word, or None for a link."""
    n = 2*m
    labels = perm(n, word)
    mate = [labels.index(x ^ 1) for x in labels]
    order = []
    x = 0
    while mate[x] != n-1:
        y = mate[x]
        if y == 0:
            return None
        order.append(y)
        x = ((y-1) ^ 1)+1
        if x == 0 or len(order) >= m:
            return None
    if len(order) != m-1:
        return None
    shift = arrange(2, [(i, i+1) for i in range(1, n-1, 2)], order)
    labels = perm(n, word+shift)
    assert all(labels[j+1] == labels[j] ^ 1 for j in range(0, n, 2))
    unpair = arrange(1, [(i, i+1) for i in range(0, n-2, 2)], labels[:n-2:2])
    result = inv(unpair)+word+shift
    assert perm(n, result) == list(range(n))
    return result


def power(word, n):
    return word*n if n >= 0 else inv(word)*(-n)


def around(first, g, selected, size):
    """Full twist on the selected pairs, or on one pair and the next point."""
    rest = [i for i in range(g) if i not in selected]
    prep = arrange(first, [(2*i, 2*i+1) for i in range(g)],
                   [2*i for i in list(selected)+rest])
    twist = tuple(range(first, first+size-1))*size
    return prep+twist+inv(prep)


def shear(first, mat):
    """Build the symmetric matrix as even multiples of vv^t."""
    g = len(mat)
    assert transpose(mat) == mat and all(c % 2 == 0 for row in mat for c in row)
    word = ()
    for i in range(g):
        for j in range(i):
            c = mat[i][j]//2
            if c:
                word += power(around(first, g, [i, j], 4), c)
        c = (2*mat[i][i]-sum(mat[i]))//2
        if c:
            word += power(around(first, g, [i], 2), c)
    return word


def change_basis(mat):
    """Right multiply by sign changes and even elementary column additions."""
    a = [row[:] for row in mat]
    g = len(a)
    operations = []

    def negate(i):
        # Put pair i last and twist with the first end of the anchor pair.
        rest = [j for j in range(g) if j != i]
        prep = arrange(1, [(2*j, 2*j+1) for j in range(g)], [2*j for j in rest+[i]])
        return prep+(2*g-1, 2*g)*3+inv(prep)

    def add(i, j, c):
        # Add 2c times column i to column j. The corresponding transformation
        # on color coordinates is a_i -> a_i + 2c a_j.
        for r in a:
            r[j] += 2*c*r[i]
        word = negate(i)+around(1, g, [i, j], 3)
        operations.append(power(word, c))

    for k in range(g):
        for l in range(k+1, g):
            while a[k][l]:
                i, j = sorted((k, l), key=lambda t: abs(a[k][t]))
                c = -round(Fraction(a[k][j], 2*a[k][i]))
                assert c
                add(i, j, c)
        assert abs(a[k][k]) == 1
        if a[k][k] < 0:
            for r in a:
                r[k] *= -1
            operations.append(negate(k))
        for j in range(k):
            if a[k][j]:
                add(k, j, -a[k][j]//2)
    assert a == eye(g)
    return tuple(x for op in reversed(operations) for x in op)


def normalize(m, word):
    g = m-1
    word = align(m, word)
    if word is None:
        return {"result": "multiple components"}
    f = fox(g, word)
    a = [r[:g] for r in f[:g]]
    c = [r[:g] for r in f[g:]]
    det, ia = determinant_inverse(a)
    if abs(det) != 1:
        return {"result": "fails determinant", "determinant": abs(det)}
    ji = [[int(j <= i) for j in range(g)] for i in range(g)]
    right = shear(2, product(product(c, ia), transpose(ji)))
    left = change_basis(a)
    fixed = left+word+right
    top_right = [r[g:] for r in fox(g, fixed)[:g]]
    correction = shear(1, [[-x for x in r] for r in product(top_right, ji)])
    output = rational["tl"]["multiply"](correction, fixed)
    assert fox(g, output) == eye(2*g)
    assert perm(2*m, output) == list(range(2*m))
    return {"result": "Torelli representative", "bridges": m, "word": output}


def closed_ray(m, word):
    """Bracket of the bridge closure, up to a signed monomial."""
    cover = tuple([2*m-1]+[(i ^ 1)+1 for i in range(2*m-2)]+[0])
    out = {}
    add = rational["tl"]["add_shift"]
    for state, p in rational["bracket"](rational["adjacent"](m), word).items():
        left = set(range(2*m))
        circles = 0
        while left:
            i = min(left)
            while i in left:
                left.remove(i)
                left.remove(state[i])
                i = cover[state[i]]
            circles += 1
        for _ in range(circles-1):
            tmp = {}
            add(tmp, p, 1, -1)
            add(tmp, p, -1, -1)
            p = tmp
        add(out, p)
    lo = min(out)
    sign = 1 if out[lo] > 0 else -1
    return {i-lo: sign*c for i, c in out.items()}


def self_test():
    for m, braid, determinant in (
        (2, (), None), (3, (1,), None), (2, (1,)*3, 3), (3, (1, -2)*2, 5),
        (2, (1,), 1), (3, (1, 2)*5, 1), (3, (-1, -2)*5, 1),
        (4, (1, 2)*5+(3,), 1), (4, (1, -2, 3), 1), (5, (1, 2, 3, 4)*3, 1)
    ):
        word = from_braid(m, braid)
        result = normalize(m, word)
        if determinant is None:
            assert result["result"] == "multiple components"
            continue
        if determinant != 1:
            assert result["determinant"] == determinant
            continue
        ray = closed_ray(m, word)
        assert ray == closed_ray(m, result["word"])
        assert (ray == {0: 1}) == (len(braid) == m-1)
        assert normalize(m, result["word"]) == result
    for g in (1, 2, 3, 4):
        # Check the two symmetric shear actions independently.
        mat = [[2*(i+j+1) for i in range(g)] for j in range(g)]
        j = [[int(i == k)-int(i == k+1) for k in range(g)] for i in range(g)]
        b, c = product(mat, j), product(mat, transpose(j))
        assert [r[g:] for r in fox(g, shear(1, mat))[:g]] == b
        assert [r[:g] for r in fox(g, shear(2, mat))[g:]] == [[-x for x in r] for r in c]
    print("Pairings, determinants, symmetric shears, identity actions and bracket comparisons passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--braid", type=int, metavar="M")
    mode.add_argument("--bridges", type=int, metavar="M")
    mode.add_argument("--self-test", action="store_true")
    parser.add_argument("moves", type=int, nargs="*")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    m = args.braid if args.braid is not None else args.bridges
    if m < 2:
        parser.error("use at least two strands or bridges")
    bound = m-1 if args.braid else 2*m-2
    if any(not 1 <= abs(x) <= bound for x in args.moves):
        parser.error(f"use signed indices 1 through {bound}")
    word = tuple(args.moves)
    if args.braid:
        word = from_braid(m, word)
    print(json.dumps(normalize(m, word)))


if __name__ == "__main__":
    main()
