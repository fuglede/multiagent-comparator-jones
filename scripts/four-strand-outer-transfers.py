#!/usr/bin/env python3
"""All integral j giving a Jones-one knot for (c a^-1)^j times one four-braid.

Use abc for the successive generators and capitals for inverses.
The abbreviations v=b c A B and d=b a c b a c denote the shift and half twist.
Example: python3 scripts/four-strand-outer-transfers.py cAcAvAAAdV
See notes/four-strand-outer-transfers.md.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
import runpy


def inv(word):
    return word[::-1].swapcase()


def expand(word):
    substitutions = dict(a="a", b="b", c="c", v="bcAB", d="bacbac")
    substitutions.update({g.upper(): inv(w) for g, w in substitutions.items()})
    return "".join(substitutions[g] for g in word)


def add(*polys):
    out = Counter()
    for p in polys:
        out.update(p)
    return {i: x for i, x in out.items() if x}


def shift(p, k, sign=1):
    return {i+k: sign*x for i, x in p.items()}


def times(p, q):
    return add(*(shift(p, i, x) for i, x in q.items()))


def burau(word, n):
    # Matrices over Z[y,y^-1] with y=-t. Only one row changes.
    rows = [[{0: 1} if i == j else {} for j in range(n)] for i in range(n)]
    for g in reversed(word):
        i = "abc".index(g.lower()) % n
        sign = 1 if g.islower() else -1
        for j in range(n):
            terms = [shift(rows[i][j], sign)]
            if i:
                terms.append(shift(rows[i-1][j], 1, -1) if sign > 0 else rows[i-1][j])
            if i+1 < n:
                terms.append(rows[i+1][j] if sign > 0 else shift(rows[i+1][j], -1, -1))
            rows[i][j] = add(*terms)
    return rows


def trace(rows):
    return add(*(row[i] for i, row in enumerate(rows)))


def check_reversal(word, m, l, denominator):
    """Verify both off-diagonal ratios and their derivative in the fold."""
    matrix = burau(word, 3)
    den = {0: 1, 1: -1}
    x, h, z = [add(row[0], times(den, row[1]), shift(row[2], 1, -1)) for row in matrix]
    h1 = add(times(den, matrix[0][0]), shift(matrix[1][0], 0, -1))
    h2 = add(times(den, matrix[2][2]), shift(matrix[1][2], 1))
    assert h1 == shift(h2, m)
    numerator = {l-i: v for i, v in denominator.items()}
    factor = times(numerator, {0: 1, 2: 1})
    assert times(denominator, add(times(den, x), shift(h, 0, -1))) == shift(
        times(factor, matrix[1][2]), m)
    assert times(denominator, add(times(den, z), shift(h, 1))) == times(factor, matrix[1][0])
    (p, _), (r, s) = [[sum(f.values()) for f in row] for row in burau(word, 2)]
    value = sum(denominator.values())
    derivative = sum(i*v for i, v in denominator.items())
    assert (p-s)*value == r*((m+2*l)*value - 4*derivative)


def polynomial_test(word, fold, writhe):
    matrix = burau(word, 3)
    den = {0: 1, 1: -1}
    s = {-1: -1, 1: -1}
    wt = add(s, {0: 1})
    t0 = add(times(s, wt), {0: -1})
    k = (writhe+1)//2
    target = shift(den, -k, (-1)**(k % 2))
    h1 = add(times(den, matrix[0][0]), shift(matrix[1][0], 0, -1))
    h2 = add(times(den, matrix[2][2]), shift(matrix[1][2], 1))
    a, b = times(wt, h1), times(wt, h2)
    c = add(times(den, add(t0, times(wt, trace(matrix)), trace(fold),
                           shift(target, 0, -1))), shift(a, 0, -1), shift(b, 0, -1))
    # a*y^(-j) + c + b*y^j = 0. At least two highest degrees must tie.
    if not (a or b or c):
        return "all"
    candidates = set()
    if a and c:
        candidates.add(max(a)-max(c))
    if b and c:
        candidates.add(max(c)-max(b))
    if a and b and (max(a)-max(b)) % 2 == 0:
        candidates.add((max(a)-max(b))//2)
    return sorted(j for j in candidates if not add(shift(a, -j), c, shift(b, j)))


def free_kernel(word):
    # For p(word)=1 read off the free word in u=cA, v=b u B.
    images = {"a": ("u", "Uv"), "A": ("u", "uv"),
              "b": ("v", "vUv"), "B": ("uVu", "u")}
    out = []
    for g in reversed(word):
        x, y = images[g.replace("c", "a").replace("C", "A")]
        table = {"u": x, "v": y, "U": inv(x), "V": inv(y)}
        pieces = out
        out = list({"c": "u", "C": "U"}.get(g, ""))
        for letter in pieces:
            for z in table[letter]:
                if out and out[-1] == z.swapcase():
                    out.pop()
                else:
                    out.append(z)
    return out


def plus(g, h):
    return g[0]+h[0], g[1]+h[1]


def transfer(g, j):
    return g[0]-j, g[1]+j


def reduce_word(gaps, signs):
    # Keep a stack. A pinch brings the swapped L-factor to the previous gap.
    gs, ds = [gaps[0]], []
    for sign, g in zip(signs, gaps[1:]):
        if ds and ds[-1] == -sign and gs[-1][int(sign < 0)] == 0:
            ds.pop()
            middle = gs.pop()
            gs[-1] = plus(plus(gs[-1], middle[::-1]), g)
        else:
            ds.append(sign)
            gs.append(g)
    return gs, ds


def normal_form(word, e, q):
    kernel = free_kernel(word + expand("D"*e) + ("A"*q if q > 0 else "a"*(-q)))
    gs, ds = [(0, 0)], []
    for letter in kernel:
        sign = 1 if letter.islower() else -1
        if letter.lower() == "u":
            gs[-1] = transfer(gs[-1], sign)
        else:
            ds.append(sign)
            gs.append((0, 0))
    gs[-1] = plus(gs[-1], (q, 0))
    return reduce_word(gs, ds)


def seam(gaps, signs, e):
    if signs[-1] != -((-1)**e)*signs[0]:
        return None
    h = plus(gaps[-1], gaps[0][::-1] if e else gaps[0])
    return -signs[-1] * (-1)**e * h[int(signs[-1] > 0)]


def unknots(word, e, q):
    gs, ds = normal_form(word, e, q)
    if len(ds) <= 1-e:
        return "all"
    j = seam(gs, ds, e)
    if j is None:
        return []
    gs[0] = transfer(gs[0], j)
    while len(ds) > 1-e:
        if seam(gs, ds, e) != 0:
            return []
        # Move the first gap and letter through the tail, cancelling at the seam.
        last = plus(gs[-1], gs[0][::-1] if e else gs[0])
        gs = gs[1:-1]
        gs[-1] = plus(gs[-1], last[::-1])
        gs, ds = reduce_word(gs, ds[1:-1])
    return [j]


def analyze(source):
    word = expand(source)
    w = sum(1 if g.islower() else -1 for g in word)
    if w % 2 == 0:
        return {"Jones one": [], "unknots": []}
    if w < 0:
        answer = analyze(source.swapcase())
        return {key: [-j for j in reversed(val)] if isinstance(val, list) else val
                for key, val in answer.items()}
    fold = burau(word, 2)
    js = polynomial_test(word, fold, w)
    answer = {"Jones one": js}
    if not js:
        answer["unknots"] = []
    elif sum(fold[1][0].values()) == 0:
        # The upper shear and writhe determine the fold. Use this only
        # after a unit value is found, so the three-row theorem applies.
        q = sum(fold[0][1].values()) * sum(fold[0][0].values())
        e = (w-q)//6
        assert (e, q) in ((0, 1), (1, -3), (1, -5))
        us = unknots(word, e, q)
        assert js == "all" or (us != "all" and set(us).issubset(js))
        answer["unknots"] = us
    else:
        answer["unknots"] = "outside the word test"
    return answer


def self_test():
    for model in ("av", "cv", "aV", "aacvCC", "AAAd", "AAAAAd", "ACCd", "VcvavVCv"):
        assert analyze(model) == {"Jones one": "all", "unknots": "all"}
    for model, x in (("AAAd", "v"), ("AAAAAd", "VcaV"), ("cv", "vav"),
                     ("av", "Vav"), ("aV", "vacV")):
        word = "cAcA" + x + model + inv(x)
        assert analyze(word)["unknots"] == [-2]
        assert analyze(word.swapcase())["unknots"] == [2]
    assert 0 in analyze("abc")["Jones one"]
    assert analyze("abcabc")["Jones one"] == []
    assert analyze("b")["Jones one"] == [-1, 1]
    check_reversal("aCb", 2, -1, {0: 1})
    check_reversal(expand("av"), 3, -3, {0: 1})
    # Equal nonunit Jones. This case genuinely needs a denominator.
    check_reversal("abacBBaaccb", 1, 3, {0: 1, 1: 1, 2: 2, 3: 1})

    tl = runpy.run_path(str(Path(__file__).with_name("jones-power-test.py")))

    def direct(source, j):
        prefix = ("cA" if j > 0 else "aC") * abs(j)
        word = tuple(("abc".index(x.lower())+1) * (1 if x.islower() else -1)
                     for x in prefix + expand(source))
        if tl["cycle_length"](tl["permutation"](4, word)) != 4:
            return False
        w = sum(1 if i > 0 else -1 for i in word)
        total = {}
        for block in (0, 1, 2):
            p = dict(tl["traces"](4, block, word, (1,)))[1]
            for h in range(2*block-4, 5-2*block, 2):
                tl["add_shift"](total, p, w+h)
        return total == {-1: 1, 1: 1}

    for source in ("b", "abc", "aaBcB", "cv", "cAcAvAAAdV", "aaabcaBCb"):
        js = analyze(source)["Jones one"]
        for j in (-2, -1, 0, 1, 3):
            assert direct(source, j) == (js == "all" or j in js)
    print("Fold, mirror, cyclic reduction and independent TL checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.word is None or any(g.lower() not in "abcvd" for g in args.word):
        parser.error("supply a word on abcvd and their uppercase inverses")
    print(json.dumps(analyze(args.word), indent=2))


if __name__ == "__main__":
    main()
