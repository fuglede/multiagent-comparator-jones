#!/usr/bin/env python3
"""From a single braid to a rational tangle and a periodic closure.

All words are signed Artin indices in execution order. With m strings
use a braid on 2m-1 ends (last end fixed). With --even start one
strand lower. With --tangle use a braid on all 2m ends applied to
the adjacent matching instead.
With --face, test the three distinguished ends on such a tangle.
The program never enumerates braid words. See notes/jones-rational-kernel.md.
"""

import argparse
import json
from pathlib import Path
import runpy

three = runpy.run_path(str(Path(__file__).with_name("jones-periodic-three.py")))
action, rank = three["boundary_action"], three["subgroup_rank"]
tl = three["tl"]
inverse, multiply = tl["inverse"], tl["multiply"]


def adjacent(m):
    return tuple(i ^ 1 for i in range(2*m))


def images(m, moves):
    return action([(s*i,) for i in range(1, m+1) for s in (1, -1)], moves)


def bracket(state, moves):
    """Sparse matching coefficients, omitting a common crossing phase."""
    out = {state: {0: 1}}
    for move in moves:
        caps = {s: tl["cap"](s, abs(move)-1) for s in out}
        out = tl["advance"](out, caps, 1 if move > 0 else -1)
    return out


def ray(vector, state):
    return (len(vector) == 1 and state in vector and len(vector[state]) == 1
            and abs(next(iter(vector[state].values()))) == 1)


def flatten(m):
    """Take (12) and a nested matching on 3..2m to the adjacent matching."""
    word = []
    for first in range(3, 2*m-1, 2):
        center = (first+2*m)//2
        for i in range(center-1, first-1, -1):
            word.extend((i, i+1))
    return tuple(word)


def compression(m):
    # In the quotient by the first pair loop use the free basis
    # a, x_1,...,x_{k-1}, y_1,...,y_{k-1}, p, with p = y_1...y_k.
    k = m-1
    x, y = tuple(range(2, k+1)), tuple(range(k+1, 2*k))
    p = 2*k
    return ([(1,), (-1,)] + [(l,) for l in y] + [inverse(y)+(p,), (-p,)+x]
            + [(-l,) for l in reversed(x)])


def twist_count(m, word):
    p = 2*(m-1)
    level = low = high = 0
    for letter in word:
        if abs(letter) == p:
            level += 1 if letter > 0 else -1
            low, high = min(low, level), max(high, level)
    return high-low+1


def moved_pair(m, braid):
    """A conjugate moving the first pair loop, or None for a central braid."""
    rotation = tuple(range(2*m-1, 0, -1))
    initial = compression(m)
    for i in range(2*m-2):
        change = rotation*i
        word = change + braid + inverse(change)
        loop = multiply(*action(initial, word)[:2])
        if loop:
            return i, word, loop
    return None


def distinguish(m, braid):
    """Produce a conjugate changing the adjacent tangle at its first pair."""
    result = moved_pair(m, braid)
    if result is None:
        return None
    i, word, loop = result
    n = twist_count(m, loop)
    twist = tuple(range(3, m+1))*((m-1)*n)
    prepare = inverse(flatten(m)) + twist
    moves = prepare + word + inverse(prepare)
    assert multiply(*images(m, moves)[:2])
    return {"moved pair starts at": i+1, "full twists": n, "tangle": moves}


def promote(m, braid):
    """Choose one of the conjugate full twists on all but one strand."""
    n = 2*m-2
    rotation = tuple(range(1, n))
    twist = rotation[:-1]*(n-1)
    identity = [(i,) for i in range(1, n+1)]
    for i in range(n):
        test = inverse(rotation*i)+twist+rotation*i
        commutator = braid+test+inverse(braid)+inverse(test)
        if tl["free_action"](n, commutator) != identity:
            return commutator
    return None


def shuffle(w, j):
    """Keep 1,2 and the first end of every other pair except j on top."""
    assert 2 <= j <= w
    # Move the second end of each through pair past all later pairs.
    labels = list(range(1, 2*w+1))
    word = []

    def step(p):
        labels[p-1], labels[p] = labels[p], labels[p-1]
        word.append(p)

    stop = 2*w
    for l in range(2, w+1):
        if l != j:
            for p in range(labels.index(2*l)+1, stop):
                step(p)
            stop -= 1
    # Slide the j cap across the remaining first ends to just below the cut.
    while labels.index(2*j-1) < w:
        p = labels.index(2*j-1)+1
        step(p+1)
        step(p)
    assert labels[:w] == [1, 2]+[2*i-1 for i in range(2, w+1) if i != j]
    return tuple(word)


def closure(m, moves):
    """Input is pure on pairs and distinct from the target at the first pair."""
    w = m + (m % 2 == 0)
    initial = images(w, moves)
    assert multiply(*initial[:2])
    for j in range(2, m+1):
        change = shuffle(w, j)
        face = action(initial, change)
        assert face[:w] == initial[:2]+[initial[2*i-2] for i in range(2, w+1) if i != j]
        if rank(face[:w]) == rank(face[w:]) == w:
            return {"cut width": w, "omitted pair": j, "face ranks": [w, w],
                    "closure word": moves + change}
    raise AssertionError("no injective cut found")


def solve(m, braid, tangle=False, even=False):
    if tangle:
        data = images(m, braid)
        i = next((i for i in range(0, 2*m, 2) if multiply(*data[i:i+2])), None)
        if i is None:
            return {"result": "unchanged tangle"}
        out = {"tangle": braid+tuple(range(1, 2*m))*i}
    else:
        if even:
            braid = promote(m, braid)
            if braid is None:
                return {"result": "central braid"}
        out = distinguish(m, braid)
        if out is None:
            return {"result": "central braid"}
    moves = out["tangle"]
    if not ray(bracket(adjacent(m), moves), adjacent(m)):
        return {**out, "result": "different bracket ray"}
    out.update(closure(m, moves))
    out["result"] = "nontrivial Jones-one knot at every proper period"
    return out


def triple(m, braid):
    """Does the image of the adjacent matching have a visible top cap?"""
    vector = bracket(adjacent(m), braid)
    if any(min(state[:3]) >= 3 for state in vector):
        return {"result": "nonzero three-end part"}
    r = rank(images(m, braid)[:3])
    if r == 2:
        return {"result": "cap disk", "triple rank": r}
    assert r == 3
    result = solve(m, braid+(1, 2)*3+inverse(braid), tangle=True)
    assert "closure word" in result
    return {**result, "triple rank": r}


def self_test():
    for m in (3, 4, 5):
        initial = adjacent(m)
        nested = (1, 0)+tuple(range(2*m-1, 1, -1))
        assert ray(bracket(nested, flatten(m)), initial)
        assert not multiply(*compression(m))
        assert solve(m, tuple(range(1, 2*m-1))*(2*m-1))["result"] == "central braid"
        assert promote(m, tuple(range(1, 2*m-2))*(2*m-2)) is None
        assert moved_pair(m, promote(m, (1, 1))) is not None
        assert solve(m, (1, 1), True)["result"] == "unchanged tangle"
        assert triple(m, (2, 4, -5, 1))["result"] == "cap disk"
        assert triple(m, (2, 4, 3))["result"] == "nonzero three-end part"
        for j in range(2, m+1):
            assert ray(bracket(initial, shuffle(m, j)), nested)
        for word in ((1, 1), (2, 2), (2*m-2,)*2, (2, 3, 3, -2)):
            test = distinguish(m, word)
            assert test is not None
            tangle = test["tangle"]
            assert multiply(*images(m, tangle)[:2])
            witness = closure(m, tangle)
            w = witness["cut width"]
            final = images(w, witness["closure word"])
            assert rank(final[:w]) == rank(final[w:]) == w
            assert not ray(bracket(initial, tangle), initial)
    assert solve(3, (4, 4), True)["result"] == "different bracket ray"
    # A full twist on one half of the nested system conjugates it by p^-1.
    for m in (3, 4, 5):
        base = images(m, inverse(flatten(m)))
        y = base[2:m+1]
        p = multiply(*y)
        twist = tuple(range(3, m+1))*(m-1)
        assert action(base, twist) == (base[:2]+[multiply(inverse(p), z, p) for z in y]
                                       + base[m+1:])
    print("Pair loops, compression, twists, matching slides, center and both face ranks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--strings", type=int, default=3, metavar="M")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--tangle", action="store_true")
    mode.add_argument("--even", action="store_true")
    mode.add_argument("--face", action="store_true")
    parser.add_argument("moves", type=int, nargs="*")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    m = args.strings
    if m < 3:
        parser.error("use at least three strings")
    limit = 2*m-2+int(args.tangle or args.face)-int(args.even)
    if any(not 1 <= abs(x) <= limit for x in args.moves):
        parser.error(f"use signed indices 1 through {limit}")
    braid = tuple(args.moves)
    result = triple(m, braid) if args.face else solve(m, braid, args.tangle, args.even)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
