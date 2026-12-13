#!/usr/bin/env python3
"""Certify a nonmonomial six-end bracket using the gaps between full twists.

Apply the words and powers in order between (12)(34)(56) and (16)(23)(45).
Each integer k between words stands for (1,2)^(3k). For example
    python3 -S scripts/jones-full-twist-gaps.py '[[2,4,3],4,[3],-4,[3],4,[-3]]'
No full twists are expanded except on small self-test examples.
See notes/jones-full-twist-gaps.md.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
import runpy

here = Path(__file__).parent
three = runpy.run_path(str(here / "jones-periodic-three.py"))
loci = runpy.run_path(str(here / "jones-twist-loci.py"))
tl, caps = three["tl"], three["caps"]
one, delta = three["one"], three["delta"]
add, sub, times, shift = (three[name] for name in ("add", "sub", "times", "shift"))
inv = tl["inverse"]
S = {-2: 1, 2: 1}
D = add(S, one)
dp = [sub({}, delta), one, one, sub({}, delta), D]  # D times p


def act(v, word):
    sparse = {i: p for i, p in enumerate(v) if p}
    for x in word:
        sparse = tl["advance"](sparse, caps[abs(x)], 1 if x > 0 else -1)
    return [sparse.get(i, {}) for i in range(5)]


def interval(words, first, last):
    """pi(C M), pi(C p), or bar(pi(C^dagger Z)), with all D's cleared."""
    assert not (first and last)
    if last:
        words = [inv(w) for w in reversed(words)]
    v = [one, {}, {}, {}, {}] if first else [{}, {}, {}, one, {}] if last else dp
    for i, w in enumerate(words):
        if i:  # D times Q
            v = [sub(times(D, x), times(y, v[-1])) for x, y in zip(v, dp)]
        v = act(v, w)
    return {-i: c for i, c in v[-1].items()} if last else v[-1]


def first_gap(factors, denominator):
    """Order and coefficient of q H'/H after its constant, via distinct factors."""
    mult = Counter()
    for poly, n in [(S, 1), (D, -denominator)]+[(p, 1) for p in factors]:
        mult[tuple(sorted(shift(poly, -min(poly)).items()))] += n
    num, den = {}, one
    for key, n in mult.items():
        if n and len(key) > 1:
            f = dict(key)
            num = add(times(num, f), times(den, {i: n*i*c for i, c in key if i}))
            den = times(den, f)
    g = min(num)
    return g, num[g], g*den[0]


def check_end(words):
    def through(matching, word):
        top = set(tl["permutation"](6, word)[:3])
        return all(matching[i] not in top for i in top)

    return (through(three["basis"][0], words[0])
            and through(three["basis"][3], inv(words[-1]))
            and all(0 < sum(i < 3 for i in tl["permutation"](6, w)[:3]) < 3
                    for w in words[1:-1]))


def estimate(words, powers):
    """Extreme at zero. At least one power is positive."""
    r = len(powers)
    cuts = [-1]+[i for i, k in enumerate(powers) if k > 0]+[r]
    assert len(cuts) >= 3
    costs = [0]*r
    factors = []
    degree, lead = 6*sum(min(k, 0) for k in powers)-2, 1
    for a, b in zip(cuts, cuts[1:]):
        left, right = a == -1, b == r
        part = words[a+1:b+1]
        f = interval(part, left, right)
        if not f:
            assert not check_end(words)
            return {"zero factor on words": [a+1, b]}
        d = len(part)-1+int(not left and not right)
        value = min(f)+2*d
        loss = value+2*sum(x < 0 for w in part for x in w)
        assert 0 <= loss <= 2*sum(map(len, part))+4*d
        for j in range(max(a, 0), min(b+1, r)):
            costs[j] += loss
        degree += value
        lead *= f[min(f)]
        factors.append(f)
    gap, num, den = first_gap(factors, r-1)
    second, remainder = divmod(lead*num, den)
    assert not remainder and second
    bound = min(6*abs(k)-c for k, c in zip(powers, costs))
    result = {"gap": gap, "required magnitudes": [(gap+c)//6+1 for c in costs],
              "first possible relative change": bound}
    if bound > 0:
        result["first raw term"] = [degree, lead]
    if bound > gap:
        result["second raw term"] = [degree+gap, second]
    return result


def predict(chain):
    if not isinstance(chain, list) or len(chain) < 3 or len(chain) % 2 != 1:
        raise ValueError("use [word, k, word, ... , k, word]")
    words, powers = chain[::2], chain[1::2]
    if any(type(k) is not int or not k for k in powers):
        raise ValueError("twist counts must be nonzero integers")
    if any(not isinstance(w, list) or any(type(i) is not int or not 1 <= abs(i) <= 5
                                         for i in w) for w in words):
        raise ValueError("use lists of signed generators on six ends")
    try:
        loci["orientation"](3, [x for w in words for x in w])
        knot = True
    except ValueError:
        knot = False
    result = {"knot": knot, "passes permutation test": check_end(words)}
    if max(powers) > 0:
        result["at zero"] = estimate(words, powers)
    if min(powers) < 0:
        result["at infinity"] = estimate([[-x for x in w] for w in words], [-k for k in powers])
    low, high = (result.get(x, {}) for x in ("at zero", "at infinity"))
    certified = any("second raw term" in side for side in (low, high))
    if "first raw term" in low and "first raw term" in high:
        span = -high["first raw term"][0]-low["first raw term"][0]
        assert span >= 0
        result["raw span"] = span
        certified |= span > 0
    result["certified nonmonomial"] = certified
    return result


def self_test():
    for chain in (
        [[2, 4, 3], 3, [-3]],
        [[2, 4, 3], 3, [3], -3, [3], 3, [-3]],
        [[2, 4, 3], -3, [3], 3, [-3]],
        [[2, 4, 3], 4, [-3, 1, 2, 4], -4, [3], -4, [2, -3, -1], 4, [-3]],
        [[2, 4, 3], -4, [3], -4, [-3, 4], -4, [-3]],
        [[2, 4, 3], 3, [3], 3, [3], 3, [3], 3, [-3]],
        [[2, 4, 3], 1, [3, 3], 1, [-3]],
        [[2, 4, 3], 3, [], 3, [-3]],
        [[], 2, [-3]],
        [[2, 4, 3], 2, [], -2, [-3]],
    ):
        result = predict(chain)
        word = ()
        for i, block in enumerate(chain):
            word += loci["bridge"]["power"]((1, 2)*3, block) if i % 2 else tuple(block)
        poly = loci["bridge"]["closed_bracket"](3, word)
        for key, direction in (("at zero", 1), ("at infinity", -1)):
            side = result.get(key, {})
            terms = sorted([direction*i, c] for i, c in poly.items())
            if "first raw term" in side:
                assert terms[0] == side["first raw term"]
            if "second raw term" in side:
                assert terms[1] == side["second raw term"]
        if result["passes permutation test"]:
            assert result["certified nonmonomial"]
        if result["certified nonmonomial"]:
            assert len(poly) >= 2
    print("Signed full twists, interval losses, gaps and both extreme terms passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("chain", type=json.loads, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    try:
        print(json.dumps(predict(args.chain), indent=2))
    except ValueError as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
