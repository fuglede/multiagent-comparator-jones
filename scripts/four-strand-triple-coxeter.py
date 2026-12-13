#!/usr/bin/env python3
"""Finite boundary certificate for unlimited triple twists before signed Coxeter words.

All braid lists are in execution order. See notes/four-strand-triple-coxeter.md.
No braid search or bound on the number of powers is used.
"""

from itertools import product
from pathlib import Path
import runpy

four = runpy.run_path(str(Path(__file__).with_name("four-strand-triple-shears.py")))
act = four["gaps"]["three"]["boundary_action"]
inv = four["tl"]["inverse"]
A, B = four["twists"]
D, delta, one = four["D"], four["delta"], four["one"]
add, sub, times, shift = (four[k] for k in ("plus", "sub", "times", "shift"))
xi = [one, shift(delta, 0, -1), D]
lines = [xi, xi[::-1]]
basis = [[p, [sub(times(D, y), x) for x, y in zip(p, lines[1-i])]]
         for i, p in enumerate(lines)]
gram = [[delta, one, {}], [one, delta, one], [{}, one, delta]]

positive = (1, 2, 3)
modified = (-1, 2, 3)+inv(B)
slide = (2, 1, -3)
flips = list(product((0, 1), repeat=2))


def braid(word):
    # The last meridian enforces the sphere relation and is fixed.
    return act([(1,), (2,), (3,), (4,), (-4, -3, -2, -1)], word)


def identities():
    for x in (positive, modified):
        assert braid(x+A) == braid(B+x)
    exchanged = (2, 3, -1)
    assert braid(B+slide+inv(A)) == braid((2, 2)+exchanged+(-2, -2))
    assert braid(inv(A)+slide+B) == braid((-2, -2)+exchanged+(2, 2))
    for twist in (A, B):
        assert braid(twist+(2,)) == braid((2,)+twist)
        for x in (positive, (1, 3, 2)):
            assert four["trace"](four["columns"](inv(twist)+x)) != four["divide_D"](
                four["numerator"](x, 1, -1))


def apply(cols, v):
    return [add(*(times(c[i], z) for c, z in zip(cols, v))) for i in range(3)]


def bounds(f):
    return max(f), -min(f)


def closing_entry(cols, i, j, r, s):
    image = apply(gram, apply(cols, basis[j][s]))
    f = add(*(times(a, b) for a, b in zip(basis[i][r], image)))
    # Divide by delta D(D-1) and by sqrt(D^2-1) for each Q index.
    return tuple(d-5-2*r-2*s for d in bounds(f))


def target(word, total, cols):
    t = four["divide_D"](four["numerator"](word, 1, total))
    v = cols[1]
    z = add(v[0], times(delta, v[1]), v[2])
    f = sub(shift(times(delta, t), -3*total), shift(z, 3*total))
    return tuple(d-1 for d in bounds(f))


def margin(entries, goal, x, y, base, penalties, unflipped=False):
    """Best excess at either end where the top path is unique."""
    excess = []
    for end in (0, 1):
        values = [base+entries[x ^ end ^ a, y ^ end ^ b][end]-penalties(a, b)
                  for a, b in flips]
        top = max(values)
        if values.count(top) == 1 and (not unflipped or values[0] == top):
            excess.append(top-goal[end])
    assert excess and max(excess) > 0
    return max(excess)


def check(word, total):
    cols = four["columns"](word)
    goal = target(word, total, cols)
    short, long = [], []
    for i, j in flips:
        if word in (positive, modified) and (i, j) == (0, 1):
            continue  # X A = B X
        entries = {(r, s): closing_entry(cols, i, j, r, s) for r, s in flips}
        for values in zip(*entries.values()):
            assert max(values)-min(values) < 14
        for x, y in flips:
            can_slide = word == slide and i != j and (x, y) == (i, j)
            if i != j and x != y:
                # The two magnitudes are h and h+|total|. For h>=2
                # insist on the unflipped path, which then stays maximal.
                for h in (1, 2):
                    if h == 1 and can_slide:
                        continue
                    u = h+int(total == 2*x-1)
                    v = h+int(total == 2*y-1)
                    def penalty(a, b):
                        return 6*(a*u+b*v)+2*(a != b)
                    short.append(margin(entries, goal, x, y, 3*(u+v), penalty, h == 2))
            # At least three powers. Parity fixes the least number of
            # powers and a possible extra unit of absolute exponent.
            base = 3+int(i != j)+4+2*int(x == y)+3*int((i == j) != bool(total))
            for l, r in product((4, 8, 10, 14), repeat=2):
                if can_slide and l == r == 4:
                    continue
                long.append(margin(entries, goal, x, y, base, lambda a, b: a*l+b*r))
    return goal, min(short), min(long)


def main():
    identities()
    for word, sums in ((positive, (0, -1)), (modified, (1,)), ((1, -2, 3), (0,)),
                       ((1, 3, 2), (0, -1)), (slide, (0,)), ((1, 3, -2), (0,))):
        for s in sums:
            goal, short, long = check(word, s)
            print(word, s, "target", goal, "minimum margins", short, long)
    print("Braid identities and all boundary inequalities passed.")


if __name__ == "__main__":
    main()
