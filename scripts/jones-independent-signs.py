#!/usr/bin/env python3
"""Small one-sign graph identities in notes/jones-independent-signs.md.

Only the induced graph on one sign, and one new vertex, enter the
classification. There is no enumeration of signed lengths or diagrams.
"""

from functools import lru_cache
from itertools import combinations_with_replacement


def rank(rows):
    basis = {}
    for value in rows:
        while value and value.bit_length() in basis:
            value ^= basis[value.bit_length()]
        if value:
            basis[value.bit_length()] = value
    return len(basis)


def transpose(rows, width):
    return tuple(sum(1 << i for i, row in enumerate(rows) if row >> j & 1)
                 for j in range(width))


@lru_cache(None)
def polynomial(rows, width):
    """G in ascending powers, padded through d = number of vertices - rank."""
    out = [0]*(len(rows)+width-rank(rows)+1)
    for left in range(1 << len(rows)):
        selected = [x for i, x in enumerate(rows) if left >> i & 1]
        for right in range(1 << width):
            size = len(selected)+right.bit_count()
            power = size-rank(x & right for x in selected)
            out[power] += (-1)**size
    return tuple(out)


def extensions(rows, width):
    """All possible coefficients in degree d+1 on adding one same-side row."""
    for new in range(1 << width):
        extended = rows+(new,)
        if rank(extended) == rank(rows):
            yield polynomial(extended, width)[-1]


def survivors(height, width):
    for rows in combinations_with_replacement(range(1 << width), height):
        if width == 2 and rows.count(1) < rows.count(2):
            continue  # swap the two column vertices
        g = polynomial(rows, width)
        if g[-1]:
            continue
        if g[-2]:
            assert all(g[-2]*x <= 0 for x in extensions(rows, width))
            assert all(g[-2]*x <= 0 for x in extensions(transpose(rows, width), height))
            continue
        yield ''.join(map(str, rows))


TABLE = {
    (2, 1): [],
    (3, 1): ["111"], (2, 2): [],
    (4, 1): ["0111", "1111"], (3, 2): ["111", "113", "123"],
    (4, 2): ["0111", "0113", "0123", "1111", "1112", "1113", "1122", "1123"],
}


def check_exception():
    # The small star and all one-vertex additions to its center's side.
    assert polynomial((7,), 3) == (1, -1, 0, 0)
    assert [polynomial((7, x), 3) for x in (0, 1, 3, 7)] == [
        (1, -2, 1, 0, 0), (1, -1, 0, 0), (1, 0, -2, 1), (1, 1, -5, 4, -1)]
    # The six-vertex exception. The four short/long neighbors have rows
    # 1,1,1,3. Removal of the main center leaves three isolated vertices
    # and a single edge.
    rows = (1, 1, 1, 3)
    assert polynomial(rows, 2) == (1, -1, 0, 0, 0)
    assert [polynomial(r, w)[4:] for r, w in (
        ((0, 0, 0, 1), 1), ((1, 1, 1, 1), 1),
        ((1, 1, 3), 2), ((1, 1, 1), 2))] == [(1,), (0,), (), (0,)]
    for new in range(4):
        assert polynomial(rows+(new,), 2)[4:] == (0, 0)
    # Each new column can meet at most one of the first three rows.
    for new in (0, 1, 2, 4, 8, 9, 10, 12):
        assert not any(polynomial((15, 8, new), 4)[4:])


def det(matrix):
    if not matrix:
        return 1
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in matrix[1:]])
               for j, x in enumerate(matrix[0]) if x)


def check_matrices():
    # Forest matrix with all edge entries -1. Check Sylvester's criterion.
    for (a, b), codes in TABLE.items():
        for code in codes:
            z = [[2*int(i == j) for j in range(a+b)] for i in range(a+b)]
            for i, digit in enumerate(code):
                for j in range(b):
                    if (int(digit) >> j) & 1:
                        z[i][a+j] = z[a+j][i] = -1
            if (a, b, code) == (4, 2, "1113"):
                assert det(z) == -4
                for i, value in enumerate((4, 4, 4, 12, 44)):
                    z[i][i] += 2
                    assert det(z) == value
                    assert all(det([r[:k] for r in z[:k]]) > 0 for k in range(1, a+b+1))
                    z[i][i] -= 2
            elif code == "1111":
                assert det(z) == 0
            else:
                assert det(z) > 1
                assert all(det([r[:k] for r in z[:k]]) > 0 for k in range(1, a+b+1))


if __name__ == "__main__":
    for shape, expected in TABLE.items():
        assert list(survivors(*shape)) == expected
    check_exception()
    check_matrices()
    print("Verified the one-sign tables, exceptional extensions and determinant bounds.")
