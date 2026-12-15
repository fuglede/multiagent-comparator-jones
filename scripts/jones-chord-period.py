#!/usr/bin/env python3
"""Compare the period formula with exact geometry in jones-chord-period.md."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
many = cycles["many"]


def chord_graph(word):
    rows = cycles["flow"]["interlacement"](word)
    return [{i for i in range(len(rows)) if row >> i & 1} for row in rows]


def faces(word, ns):
    """Choose endpoints (t,t^2) at powers of two, in strictly convex position.

    A chord line is y=(a+b)x-ab. Inside the convex hull, sign vectors
    distinguish cells. Cells touching a gap between consecutive ends
    are unbounded when the boundary is removed. All tests are integral.
    """
    n = len(ns)
    tips = [[1 << k for k, x in enumerate(word) if x == i] for i in range(n)]
    lines = [(a+b, a*b) for a, b in tips]
    exterior = set()
    for i, ends in enumerate(tips):
        for t in ends:
            side = sum(1 << j for j, (m, c) in enumerate(lines) if t*t-m*t+c > 0)
            exterior.update([side, side | (1 << i)])
    cells = set()
    corners = {}
    for i, row in enumerate(ns):
        for j in row:
            if j <= i:
                continue
            a, b = lines[i]
            c, d = lines[j]
            # Homogeneous coordinates of the crossing.
            x, y, z = b-d, b*c-a*d, a-c
            assert z
            side = 0
            for k, (m, l) in enumerate(lines):
                if k in (i, j):
                    continue
                sign = (y-m*x+l*z)*z
                assert sign, "triple intersection"
                if sign > 0:
                    side |= 1 << k
            corners[i, j] = side
            cells.update([side, side | (1 << i), side | (1 << j),
                          side | (1 << i) | (1 << j)])
    bounded = cells - exterior
    free = bounded.copy()
    for x, y, z in many["cycles"](ns, 3):
        i, j, k = sorted([x, y, z])
        mask = (1 << i) | (1 << j) | (1 << k)
        pattern = (corners[i, j] & (1 << k) | corners[i, k] & (1 << j)
                   | corners[j, k] & (1 << i))
        free = {side for side in free if side & mask != pattern}
    return bounded, free


def triangle_rank(ns):
    basis = {}
    n = len(ns)
    for tri in many["cycles"](ns, 3):
        v = sum(1 << (i*n+j) for i, j in many["sides"](tri))
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    return len(basis)


def geometric_lengths(word, ns, region):
    """Orient the chords counterclockwise about the chosen region."""
    start, end = [], []
    for i in range(len(ns)):
        a, b = [k for k, v in enumerate(word) if i == v]
        if not (region >> i & 1):
            a, b = b, a
        start.append(a)
        end.append(b)
    size = len(word)
    out = [{j for j in row if (start[j]-start[i]) % size < (end[i]-start[i]) % size}
           for i, row in enumerate(ns)]
    weight = {}
    for tri in many["cycles"](ns, 3):
        x, y, z = sorted(tri, key=lambda x: -len(out[x] & set(tri)))
        assert {y, z} <= out[x] and z in out[y]
        for i, j, w in [(x, y, 1), (y, z, 1), (x, z, 2)]:
            assert weight.setdefault((i, j), w) == w
            assert weight.setdefault((j, i), -w) == -w
    assert len(weight) == sum(map(len, ns))
    return weight


def check(word, K=None):
    ns = chord_graph(word)
    bounded, free = faces(word, ns)
    rank = sum(map(len, ns))//2 - len(ns) + sum(
        1 for _ in many["sparse"]["components"](range(len(ns)), ns))
    assert len(bounded) == rank
    assert len(free) == rank-triangle_rank(ns)
    if K is None:
        return
    region, = free
    weight = geometric_lengths(word, ns, region)
    h = {0: 0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in ns[i]:
            level = (h[i]+weight[i, j]) % K
            if j not in h:
                stack.append(j)
            assert h.setdefault(j, level) == level
    assert len(h) == len(ns) and set(h.values()) == set(range(K))
    for w in (word, word[::-1]):
        for k in range(len(w)):
            v = w[k:]+w[:k]
            assert many["chord_period"](ns, [v.index(i) for i in range(len(ns))]) == K


def band(k):
    # Unit cycle with all length-two shortcuts, except two for k=6.
    return [v for i in range(k) for v in (
        [(i-2) % k, i] if k == 6 and i in (2, 5) else [i, (i-2) % k])]


def check_diagram():
    # The full graph has rank ten. In the attachment example the
    # pentagon has five backwards edges before cutting at separators.
    tests = run_path(str(Path(__file__).with_name("jones-clique-separators.py")))
    tests["check_pentagon"]()


if __name__ == "__main__":
    for length in (6, 7, 8, 9, 10, 11, 14):
        check(band(length), length)
    # Duplicate a vertex of the strip. This adds wheels while keeping
    # one remaining face. Check a dependent example and two free faces.
    word = band(8)
    word[word.index(0):word.index(0)+1] = [8, 0]
    word.insert(word.index(0, 2)+1, 8)
    check(word, 8)
    check(list(range(5))*2)
    check(band(7)+[i+7 for i in band(8)])
    check_diagram()
    print("Verified face counts, directed levels and periods 6 through 11 and 14.")
