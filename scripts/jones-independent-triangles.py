#!/usr/bin/env python3
"""Check the short cycles and diagrams of jones-independent-triangles.md."""
from itertools import combinations, product
from math import comb
from pathlib import Path
from runpy import run_path

common = run_path(str(Path(__file__).with_name("jones-common-levels.py")))
cycles, many, holes = common["cycles"], common["many"], common["holes"]

# (period, compulsory levels, base word, negative lengths, crossings, c4, c5)
EXAMPLES = [
    (7, {0},
     [0, 12, 5, 6, 12, 8, 1, 2, 0, 8, 3, 9, 7, 1, 9, 10, 4, 2, 7, 10, 11, 5, 3, 11, 6, 4],
     [5, 6, 8, 5, 7, 6, 3, 4], 65, 198, 126),
    (8, {0},
     [10, 0, 6, 7, 10, 9, 1, 2, 0, 9, 3, 11, 8, 1, 11, 12, 4, 2, 8, 12, 13, 5, 3, 13,
      14, 6, 4, 14, 7, 5],
     [6, 6, 8, 5, 8, 5, 6, 3, 4], 75, 156, 42),
    (7, {0, 3},
     [13, 9, 0, 5, 6, 9, 10, 1, 2, 10, 14, 7, 8, 14, 0, 3, 7, 11, 1, 8, 11, 2,
      12, 4, 5, 3, 12, 13, 6, 4],
     [9, 6, 3, 9, 4, 6, 4, 3, 6], 74, 240, 42),
    (8, {0, 3},
     [0, 13, 6, 7, 13, 10, 1, 2, 10, 14, 8, 9, 14, 0, 3, 8, 11, 1, 9, 11, 2,
      12, 4, 5, 3, 12, 6, 4, 7, 5],
     [8, 6, 3, 9, 3, 5, 5, 3, 3, 6], 76, 174, 168),
    (8, {0, 4},
     [14, 10, 0, 6, 7, 10, 9, 1, 2, 0, 9, 3, 11, 8, 1, 11, 12, 4, 2, 8, 12,
      3, 13, 5, 6, 4, 13, 14, 7, 5],
     [6, 6, 8, 2, 8, 4, 6, 4, 6], 74, 144, -162),
]


def check_examples():
    for k, compulsory, base, lengths, size, c4, c5 in EXAMPLES:
        n = len(lengths)
        w = [v for v in base if v < n]
        levels = list(range(k))+([3] if n == k+1 else [1, 2])
        ns, rings = common["check"](w, k, compulsory, levels)
        assert not many["two_trees"]["locally_forest"](ns)
        assert common["supports_possible"](w, ns)
        assert many["applies"](ns)
        assert all(ns[i] & ns[j] for i, row in enumerate(ns) for j in row)
        assert [v for v in w if v < k] == [
            v for i in range(k) for v in (
                [(i-2) % k, i] if (i-1) % k in compulsory else [i, (i-2) % k])]
        winding = {frozenset(r) for r in rings}
        A = sum(frozenset(r) in winding for r in holes(ns, 4))
        pentagons = holes(ns, 5)
        B = len(pentagons)
        assert all(frozenset(r) in winding for r in pentagons)
        if compulsory == {0, 3}:
            assert (A, B) == ((4, 4) if k == 7 else (0, 12))
            assert {1, 2, k, k+1} <= ns[0] & ns[3]
        elif compulsory == {0, 4}:
            assert (A, B) == (1, 3)
        else:
            assert (A, B) == ((4, 3) if k == 7 else (1, 7))
        D = sum(comb(len(ns[i] & ns[j]), 3)
                for i, j in combinations(range(n), 2) if j not in ns[i])
        q = sum(comb(len(ns[i] & ns[j]), 2)
                for i, j in combinations(range(n), 2) if j in ns[i])
        t = len(list(many["cycles"](ns, 3)))
        assert many["score"](ns, 60) <= 60*A+30*B-36*D-60 < 48+6*t+30*q
        word, signs = cycles["sparse"]["expand"](base, [0]*n, lengths)
        data = cycles["analyze"](word, signs)
        info, = data["summands"]
        assert len(signs) == size and data["erased"] == 0
        assert (info["triangles"], info["cycle_rank"]) == (t, t+1)
        assert (info["v2"], info["v3"], info["fourth"], info["fifth"]) == (0, 0, c4, c5)
        assert info["chord_period"] == k


def check_lists():
    # Omit only cycles with a forced chord to zero. A central
    # distance-two step forces both incident representatives.
    for k, expected in [
            (7, {"0135", "0235", "0245", "0246", "01235", "02456",
                 "01345", "01346", "02345", "02346"}),
            (8, {"0246", "01346", "02346", "02456", "02457",
                 "01356", "01357", "02356", "02357"})]:
        actual = set()
        for length in (4, 5):
            for steps in product((1, 2), repeat=length):
                if sum(steps) != k:
                    continue
                levels = [sum(steps[:i]) for i in range(length)]
                fixed = {v for i, d in zip(levels, steps) if d == 2 and 2 <= i <= k-4
                         for v in (i, i+2)}
                if fixed & set(levels[2:-1]) & {2, k-2}:
                    continue
                actual.add("".join(map(str, levels)))
        assert actual == expected


def check_bounds():
    def block(c, k):
        if k == 3:
            return 36*c-72
        return 36*c-30 if c >= 2 else 18

    small = [108+36*comb(a+b, 3)-60*a*b+block(a, b)+block(b, a)
             for a in range(1, 4) for b in range(1, min(a, 2)+1)]
    assert small == [84, 84, 96, 114, 186]
    for a, bound in [(4, 12), (5, 30), (6, 150)]:
        def minimum(c):
            # The first differences are increasing and positive at a.
            assert 36*comb(a, 2)+c-30*a > 0
            return min(36*comb(j, 3)+(c-30*a)*j for j in range(a+1))
        assert 36*a-78+36*comb(a, 3)+minimum(66)+2*minimum(102) == bound


if __name__ == "__main__":
    check_lists()
    check_bounds()
    check_examples()
    print("Verified both periods and all five cases on classical diagrams.")
