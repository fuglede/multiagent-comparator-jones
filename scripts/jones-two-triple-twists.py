#!/usr/bin/env python3
"""Decide Jones one by stripping words in two triple twists when applicable.

Use input (12)(34)(56), output (16)(23)(45), and give the preparations
A and B as lists of signed boundary generators. Each [name, k] in the
last list applies that preparation, k ordinary full twists on 123,
then the inverse preparation. All lists are in execution order.
See notes/jones-two-triple-twists.md.
"""

import argparse
from collections import deque
import json
from pathlib import Path
import runpy

gaps = runpy.run_path(str(Path(__file__).with_name("jones-full-twist-gaps.py")))
three = gaps["three"]
loci = gaps["loci"]


def reduced(word):
    out = deque()
    for name, k in word:
        if out and out[-1][0] == name:
            k += out.pop()[1]
        if k:
            out.append((name, k))
    return out


def weights(a, b):
    # N = D*pi_A(p_B) in q, degrees below are in t.
    n = gaps["act"](gaps["dp"], gaps["inv"](b)+tuple(a))[-1]
    assert n and all(i % 2 == 0 for i in n)
    hh = gaps["times"](n, {-i: c for i, c in n.items()})
    ss = gaps["sub"](gaps["times"](gaps["D"], gaps["D"]), hh)
    if not ss:
        return None
    d, e = max(hh)//2-2, max(ss)//2-2
    assert min(d, e) >= -2 and (d == e >= 0 or max(d, e) == 0)
    return [d, e]


def test(a, b, word):
    w = weights(a, b)
    result = {"free projective action": w is not None, "transition weights": w}
    zero, cap = {}, {}
    for side, start in (("M", 0), ("Z", 3)):
        zero[side], cap[side] = [], []
        for name, prep in (("A", a), ("B", b)):
            if not three["vector"](start, prep)[-1]:
                zero[side].append(name)
                if three["face_rank"](start, prep) == 2:
                    cap[side].append(name)
    result.update({"zeros": zero, "cap disks": cap})
    rest = reduced(word)
    geometric = True
    for side in ("M", "Z"):
        idx = 0 if side == "M" else -1
        while rest and rest[idx][0] in zero[side]:
            geometric &= rest[idx][0] in cap[side]
            if idx == 0:
                rest.popleft()
            else:
                rest.pop()
    result["remaining word"] = list(rest)
    if not rest:
        result["Jones one"] = True
        result["unknot"] = True if geometric else None
    elif zero["M"] and zero["Z"]:
        result["Jones one"] = result["unknot"] = False
    else:
        result["Jones one"] = result["unknot"] = None
    return result


def self_test():
    for a, b, word in (
        ((3,), (3, 2, 4, 3), [("B", 2), ("A", -2)]),
        ((3,), (3, 2, 4, 3), [("A", -1), ("B", 3)]),
        ((3,), (3, 2, 4, 3), [("A", 2), ("B", -1), ("B", 1), ("A", -2)]),
        ((), (2, 4, 3), [("B", 2), ("A", -1), ("B", 1)]),
        ((), (2, 4, 3), [("B", 1), ("A", -1), ("B", -1)]),
        ((), (2, 4, -3), [("B", 1), ("A", 2), ("B", 2), ("A", -2), ("B", -1)]),
        ((), (3, 2, 4, -3), [("B", 1), ("A", 1), ("B", -1)]),
        ((3,), (3,), [("B", 1), ("A", -3)]),
        ((2, 4, 3), (2, 4, -3), [("A", 1), ("B", -1)]),
    ):
        result = test(a, b, word)
        if result["Jones one"] is None:
            assert not result["zeros"]["M"] or not result["zeros"]["Z"]
            continue
        disks = [(3, a if name == "A" else b) for name, k in word]
        poly = loci["normalized"](3, (), disks, [k for name, k in word])
        assert (poly == {0: 1}) == result["Jones one"] == result["unknot"]
    assert weights((3,), (3, 2, 4, 3)) == [-2, 0]
    assert test((), (2, 4, 3), [("B", 10**30), ("A", -1)])["Jones one"] is False
    print("Both end patterns, mixed signs, coherent twists and cancellations passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    for x in ("A", "B", "word"):
        parser.add_argument(x, type=json.loads, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if not all(isinstance(prep, list)
               and all(type(i) is int and 1 <= abs(i) <= 5 for i in prep)
               for prep in (args.A, args.B)):
        parser.error("give two preparations with generators from ±1 through ±5")
    if not isinstance(args.word, list) or not all(
            isinstance(x, list) and len(x) == 2 and x[0] in ("A", "B")
            and type(x[1]) is int for x in args.word):
        parser.error("use a list of [name, integer] with names A or B")
    print(json.dumps(test(args.A, args.B, args.word), indent=2))


if __name__ == "__main__":
    main()
