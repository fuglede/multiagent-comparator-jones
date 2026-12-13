#!/usr/bin/env python3
"""Recognize C(Delta) <a> C(Delta) in B4 and give a factorization.

Use abc for the successive generators and capitals for inverses.
The output x, m, X certifies x word x^-1 = a^-m X with x, X in <b,ac>.
A negative result only applies to the input representative.
See notes/four-strand-commutator.md.
"""

import argparse
import json
from math import gcd
from pathlib import Path
import runpy

helpers = runpy.run_path(str(Path(__file__).with_name("four-strand-outer-transfers.py")))
inv = helpers["inv"]
free_kernel = helpers["free_kernel"]


def reduce_word(word):
    out = []
    for g in word:
        if out and g == out[-1].swapcase():
            out.pop()
        else:
            out.append(g)
    return "".join(out)


def commutator(word):
    flipped = word.translate(str.maketrans("acAC", "caCA"))
    d = "".join(free_kernel(word + inv(flipped)))
    assert d == d[::-1]
    return d


def normalize(i, j):
    # S=bL acts by (i,j) -> (-j,i), L by (i-2j,j).
    moves = []
    while j:
        q = (i+j)//(2*j)
        moves.append(("ac" if q >= 0 else "CA")*abs(q))
        moves.append("bac")
        i, j = -j, i-2*q*j
        assert abs(i) > abs(j)
    assert abs(i) == 1
    if i < 0:
        moves.append("bacbac")
    return reduce_word("".join(reversed(moves)))


# Right multiplication by a or b on H, Ha, Hab. Record the centralizer
# lift of the H factor in each transition.
schreier = {
    (0, "a"): ("", 1), (0, "b"): ("b", 0),
    (1, "a"): ("ac", 0), (1, "b"): ("", 2),
    (2, "a"): ("b", 2), (2, "b"): ("Bacb", 1)
}
schreier.update({(j, g.upper()): (inv(x), i)
                 for (i, g), (x, j) in schreier.items()})


def lift(word):
    state = 0
    pieces = []
    for g in word.translate(str.maketrans("cC", "aA")):
        x, state = schreier[state, g]
        pieces.append(x)
    assert state == 0
    return reduce_word("".join(pieces))


def recognize(word):
    d = commutator(word)
    result = {"commutator": d, "in double coset": False}
    i, j = d.count("u")-d.count("U"), d.count("v")-d.count("V")
    m = gcd(i, j)
    if d and (not m or (i+j)//m % 2 == 0):
        return result
    x = normalize(i//m, j//m) if m else ""
    moved = reduce_word(x + word + inv(x))
    if commutator(moved) != "u"*m:
        return result
    return {"commutator": d, "in double coset": True,
            "x": x, "m": m, "X": lift("a"*m + moved)}


def power(g, exponent):
    return (g if exponent >= 0 else inv(g))*abs(exponent)


def matrix_test(word):
    matrix = helpers["burau"](word, 3)
    left, _, right = matrix[1]
    add, shift = helpers["add"], helpers["shift"]
    j = max(left)-max(right) if left and right else 1
    if add(left, shift(right, j)):
        return {"row condition": False}
    p, _, q = (add(row[0], shift(row[2], j)) for row in matrix)
    i, k = max(p), max(q)
    assert p == {i: 1} and q == {k: 1}
    y = reduce_word(power("a", -i)+power("c", 1-k)+word+power("c", j-1))
    d = commutator(y)
    if d:
        return {"row condition": True, "nontrivial Burau kernel word in u,v": d}
    return {"row condition": True, "j": j, "i": i, "k": k, "Y": lift(y)}


def self_test():
    from itertools import product
    tl = runpy.run_path(str(Path(__file__).with_name("four-strand-centralizer-positive.py")))
    for left, d, right in product(("", "bac", "acbac", "bCAbacacBCA", "acacbac"),
                                  (-3, -1, 0, 1, 2), ("", "b", "bacbCAb")):
        word = left + ("a" if d > 0 else "A")*abs(d) + right
        answer = recognize(word)
        x, m, tail = answer["x"], answer["m"], answer["X"]
        assert m == abs(d)
        assert not commutator(x) and not commutator(tail)
        assert tl["action"](x+word+inv(x)) == tl["action"]("A"*m+tail)
    for kernel in ("uv", "uuvv", "uvUV", "uvuV"):
        word = "".join({"u": "cA", "v": "bcAB", "U": "aC", "V": "baCB"}[g]
                       for g in kernel)
        assert commutator(word) == kernel + kernel[::-1]
        assert not recognize(word)["in double coset"]
    for word in ("", "acAC", "acacbacBac", "aabbacBcc", "AAAacBacacbAC", "abc"):
        answer = matrix_test(word)
        i, j, k = (answer[key] for key in ("i", "j", "k"))
        y = answer["Y"]
        assert not commutator(y)
        assert tl["action"](word) == tl["action"](
            power("a", i)+power("c", k-1)+y+power("c", 1-j))
    assert not matrix_test("baab")["row condition"]
    print("Centralizer lifts, free commutators and Artin identities passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--matrix", action="store_true",
                        help="test B21+y^j B23=0 and recover Y")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.word is None or any(g.lower() not in "abc" for g in args.word):
        parser.error("supply a word on abc and their uppercase inverses")
    print(json.dumps((matrix_test if args.matrix else recognize)(args.word), indent=2))


if __name__ == "__main__":
    main()
