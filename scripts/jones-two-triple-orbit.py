#!/usr/bin/env python3
"""Find every way to reach a zero through coefficient using two triple twists.

Give the two circle preparations A and B, and the initial tangle as a
boundary braid on a crossingless matching. Example with a hidden cap:
    python3 -S scripts/jones-two-triple-orbit.py '[]' '[2,4,3]' '[2,4,3,1,2,1,2,1,2,-3,-4,-2]' --face
All words are in execution order. With --face also check a returned zero
in the free group. See notes/jones-two-triple-orbit.md.
"""

import argparse
import json
from pathlib import Path
import runpy

two = runpy.run_path(str(Path(__file__).with_name("jones-two-triple-twists.py")))
gaps, three = two["gaps"], two["three"]
times, sub, add, shift = (gaps[x] for x in ("times", "sub", "add", "shift"))
inv, D = gaps["inv"], gaps["D"]


def quotient(k):
    """(q^(-6k)-1)/D."""
    if k > 0:
        terms = {-6*j: -1 for j in range(1, k+1)}
    else:
        terms = {6*j: 1 for j in range(-k)}
    return sub(shift(terms, 4), shift(terms, 2))


def apply(u, v, n, bar, name, k):
    if name == "A":
        return shift(u, -6*k), add(v, times(times(quotient(k), bar), u))
    return add(u, times(times(quotient(k), n), v)), shift(v, -6*k)


def gaps_at(u, v, n, bar, d, e, direction):
    """Degrees at infinity (+) or zero (-) in the two ordered eigenbases."""
    def degree(poly):
        return max(direction*i for i in poly)

    alpha = degree(n)-2-d
    aq = sub(times(D, v), times(bar, u))
    bq = sub(times(D, u), times(n, v))
    if not aq or not bq:
        return None
    x, y = degree(u), degree(aq)-2+alpha-e
    z, w = degree(v)+alpha, degree(bq)-2-e
    return max(x, y, z, w), {"A": x-y, "B": z-w}


def turn(data):
    high, low = data
    choices = []
    for name in ("A", "B"):
        plus, minus = high[1][name], low[1][name]
        k = (plus+3)//6
        if k and abs(plus-6*k) <= 2 and abs(minus+6*k) <= 2:
            choices.append((name, k))
    assert len(choices) <= 1
    return choices[0] if choices else None


def expand(preps, moves):
    out = ()
    for name, k in moves:
        g = preps[name]
        out += g+two["loci"]["bridge"]["power"]((1, 2)*3, k)+inv(g)
    return out


def solve(a, b, moves, start=0, face=False):
    a, b, moves = tuple(a), tuple(b), tuple(moves)
    preps = {"A": a, "B": b}
    u, v = (three["vector"](start, moves+g)[-1] for g in (a, b))
    weights = two["weights"](a, b)
    result = {"distinct lines": weights is not None}
    if not u and not v:
        result.update({"zeros": "both cuts for every word", "stabilizer": "whole group"})
        if face:
            result["original face checks"] = {
                name: three["face_test"](start, moves+g) for name, g in preps.items()}
        return result
    if weights is None:
        return {**result, "zeros": "none", "stabilizer": "words of total exponent zero"}
    n = gaps["act"](gaps["dp"], inv(b)+a)[-1]
    bar = {-i: c for i, c in n.items()}
    path = []
    previous = None
    while u and v:
        data = [gaps_at(u, v, n, bar, *weights, sign) for sign in (1, -1)]
        if None in data:
            break
        height = sum(x[0] for x in data)
        assert height >= 0
        if previous is not None:
            assert height <= previous-2*abs(path[-1][1])
        previous = height
        step = turn(data)
        if not step:
            break
        path.append(step)
        u, v = apply(u, v, n, bar, *step)
    if u and v:
        return {**result, "zeros": "none", "stabilizer": "trivial"}
    assert bool(u) != bool(v)
    cut = "A" if not u else "B"
    assert not path or path[-1][0] != cut
    result.update({"zero cut": cut, "shortest word": path,
                   "all solutions": f"shortest word followed by any power of {cut}",
                   "stabilizer generator": path+[(cut, 1)]+[(s, -k) for s, k in reversed(path)]})
    if face:
        reached = moves+expand(preps, path)+preps[cut]
        result["face check"] = three["face_test"](start, reached)
        assert result["face check"]["through in q"] == {}
    return result


def self_test():
    for a, b, start, scramble, cut in (
        ((), (2, 4, 3), 0, [("B", 1)], "A"),
        ((), (2, 4, 3), 0, [("B", 2), ("A", -1), ("B", -1), ("A", 2)], "A"),
        ((3,), (3, 2, 4, 3), 3, [("A", -2), ("B", 2), ("A", 1)], "B"),
        ((3,), (3, 2, 4, 3), 0, [("B", 1), ("A", 1), ("B", -2)], "A"),
        ((3,), (3, 2, 4, -3), 0, [("B", -1), ("A", 1)], "A"),
        ((), (2, 4, -3, 4, 3, 2, -3), 0, [("B", 1), ("A", -2)], "A")
    ):
        moves = expand({"A": a, "B": b}, scramble)
        result = solve(a, b, moves, start, face=True)
        assert result["shortest word"] == [(s, -k) for s, k in reversed(scramble)]
        assert result["zero cut"] == cut
        assert result["face check"]["face rank"] == 2
    assert solve((), (), ())["stabilizer"] == "whole group"
    assert solve((), (), (), start=4)["zeros"] == "none"
    assert solve((3,), (3, 2, 4, 3), (), start=4)["zeros"] == "none"
    print("Both cuts, positive and negative powers, zero descent and face checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--start", choices=three["names"], default="11")
    parser.add_argument("--face", action="store_true")
    for x in ("A", "B", "tangle"):
        parser.add_argument(x, type=json.loads, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if not all(isinstance(prep, list)
               and all(type(i) is int and 1 <= abs(i) <= 5 for i in prep)
               for prep in (args.A, args.B, args.tangle)):
        parser.error("give the two preparations and the tangle with generators from ±1 through ±5")
    start = three["names"].index(args.start)
    print(json.dumps(solve(args.A, args.B, args.tangle, start, args.face), indent=2))


if __name__ == "__main__":
    main()
