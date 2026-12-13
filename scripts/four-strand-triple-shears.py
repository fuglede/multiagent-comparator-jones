#!/usr/bin/env python3
"""All Jones-one insertions of two powered triple twists before a fixed 4-braid.

Give the fixed braid as a JSON list in execution order. Letters A,B are
--step full twists on 123,234 respectively, with step >= 2. The bound
uses no word search. Optional --solve interpolates the two alternating
templates, so is intended for small bounds. See notes/four-strand-triple-shears.md.
"""

import argparse
from pathlib import Path
import json
import runpy

length = runpy.run_path(str(Path(__file__).with_name("jones-two-triple-length.py")))
loci, gaps = length["loci"], length["gaps"]
tl = gaps["tl"]
zero, add, mul, bar, norm, scale, at_cube = (
    length[name] for name in ("zero", "add", "mul", "bar", "norm", "scale", "at_cube"))
one, D, S, delta = (gaps[name] for name in ("one", "D", "S", "delta"))
plus, sub, times, shift = (gaps[name] for name in ("add", "sub", "times", "shift"))
epsilon = (-1, -2)
twists = ((1, 2)*3, (2, 3)*3)


def columns(word, j=1):
    basis = list(tl["states"](4, j))
    cols = [{i: one} for i in range(len(basis))]
    for x in word:
        targets = [tl["cap"](s, abs(x)-1) for s in basis]
        step = [basis.index(s) if s else None for s in targets]
        cols = [tl["advance"](v, step, 1 if x > 0 else -1) for v in cols]
    return [[v.get(i, {}) for i in range(len(basis))] for v in cols]


def trace(cols):
    return plus(*(v[i] for i, v in enumerate(cols)))


def wr(word):
    return sum(1 if i > 0 else -1 for i in word)


def numerator(word, p, total):
    """D times the necessary three-dimensional trace, variable q."""
    w = wr(word)+6*p*total
    fold = shift(trace(columns(word, 2)), 6*p*total)
    return sub(sub({-w-1: 1, 1-w: 1}, sub(plus(times(S, S), S), one)), fold)


def divide_D(f):
    if not f:
        return {}
    low = min(f)
    rem, out = f.copy(), {}
    while rem:
        j = max(rem)-2
        if j-2 < low:
            return None
        out[j] = rem[j+2]
        tl["add_shift"](rem, D, j, -out[j])
    return out


def root_test(word, p, total):
    target = divide_D(numerator(word, p, total))
    if target is None:
        return None
    t = at_cube(target)
    d = scale(-1, length["roots"][(2*(wr(word)+6*p*total)) % 3])
    x, y = ([at_cube(f) for f in columns(g)[1]] for g in (word, tl["inverse"](word)))
    z = add(*x)
    u, v = (x[2], x[0]), (y[2], y[0])
    assert u != (zero, zero) and v != (zero, zero)
    # <s,Tr> = t*z - d*bar(t) + d*bar(z) - z^2.
    k = add(mul(t, z), mul(d, bar(add(z, scale(-1, t)))), scale(-1, mul(z, z)))
    beta = scale(p, epsilon)
    wedge = scale(-1, mul(beta, k))
    return u, v, (beta, beta), z, wedge


def length_bound(word, p):
    if tl["cycle_length"](tl["permutation"](4, word)) != 4:
        raise ValueError("the fixed braid must close to a knot")
    totals = [(w-wr(word))//(6*p) for w in (-3, -1, 1, 3) if (w-wr(word)) % (6*p) == 0]
    if not totals:
        return {"result": "no solutions by writhe"}
    total, = totals
    data = root_test(word, p, total)
    if data is None:
        return {"result": "no solutions by the folded trace"}
    u, v, shear, z, wedge = data
    left, r = length["reduce_end"](u, shear)
    right, l = length["reduce_end"](v, shear)
    axes = sum(zero in side for side in (left, right))
    assert norm(z) == 1 or not axes
    size = 1
    for side in (left, right):
        size *= min(norm(x) for x in side if x != zero)
    c = 3*p*p
    top = 16*norm(wedge)
    bot = c*(c-4)**2*size
    n = 2
    while bot <= top:
        bot *= (c-2)**2
        top *= c
        n += 1
    core = n-1
    # In a one-letter core both read coordinates are nonzero.
    if core == 1:
        diff = add(length["wedge"](left, right, shear), scale(-1, wedge))
        possible = False
        for i in (0, 1):
            factor = scale(c, mul(bar(right[i]), left[i]))
            if factor != zero and diff != zero:
                num = mul(diff, bar(factor))
                possible |= not num[1] and num[0] % norm(factor) == 0
        if not possible:
            core = 0
    return {"signed total": total, "middle coefficient norm": norm(z),
            "input reduction": [("AB"[i], k) for i, k in r],
            "output reduction": [("AB"[i], k) for i, k in l],
            "axis powers": axes, "core bound": core,
            "reduced length bound": core+len(l)+len(r)+axes,
            "finitely many reduced words certified": axes < 2}

def split(cols, label):
    """Left multiply by D*P or D*(1-P) in the one-pair block."""
    axis = 2 if label == "A" else 0
    dp = [one, shift(delta, 0, -1), D]
    if not axis:
        dp.reverse()
    keep = [[times(y, v[axis]) for y in dp] for v in cols]
    other = [[sub(times(D, x), y) for x, y in zip(v, u)] for v, u in zip(cols, keep)]
    return keep, other


def equation(word, p, total, labels):
    """Multiply by D per letter, and use the signed total for the final power."""
    r = len(labels)
    assert r
    target = divide_D(numerator(word, p, total))
    for _ in labels:
        target = times(D, target)
    terms = {}
    # Start with X and apply W on the left, by cyclicity of trace.
    def visit(cols, choices):
        if len(choices) == r:
            key = tuple(-6*p*(s-choices[-1]) for s in choices[:-1])
            f = terms.setdefault(key, {})
            tl["add_shift"](f, trace(cols), 6*p*total*(1-choices[-1]))
            return
        a, b = split(cols, labels[len(choices)])
        visit(a, choices+(1,))
        visit(b, choices+(0,))
    visit(columns(word), ())
    tl["add_shift"](terms.setdefault((0,)*(r-1), {}), target, 0, -1)
    return {s: f for s, f in terms.items() if f}


def all_words(word, p, result):
    r = result.get("reduced length bound")
    if r is None:
        return {}
    total = result["signed total"]
    out = {}
    for first in (0, 1):
        labels = "".join("AB"[(first+j) % 2] for j in range(max(1, r)))
        terms = equation(word, p, total, labels)
        lattices = []
        for h in loci["solve"](len(labels)-1, terms):
            origin = h["origin"]
            point = origin+(total-sum(origin),)
            basis = [x+(-sum(x),) for x in h["basis"]]
            if r or point == (0,):
                lattices.append({"origin": point, "basis": basis})
        out[labels] = lattices
    return out


def self_test():
    for word in ((1, 2, 3), (1, -2, 3), (2, 1, -3), (1, 3, 2), (-1, 2, 3)):
        for p in (2, 3):
            result = length_bound(word, p)
            solutions = all_words(word, p, result)
            assert all(any(not any(h["origin"]) for h in group) for group in solutions.values())
            assert (result["middle coefficient norm"] == 1) or all(
                not h["basis"] for group in solutions.values() for h in group)
    for word, p, powers in (
        ((1, -2, 3), 2, [(0, 1), (1, -2), (0, 1)]),
        ((1, 2, 3), 2, [(1, 2), (0, -1)]),
        ((2, 1, -3), 3, [(0, -1), (1, 2), (0, 1)]),
        ((1, 3, 2), 2, [(1, -1), (0, 1), (1, 2), (0, 1)]),
    ):
        total = sum(k for i, k in powers)
        prefix = tuple(j for i, k in powers for j in loci["bridge"]["power"](twists[i], p*k))
        # Cancel the insertion in the fixed braid so that this is a known unknot.
        x = tl["inverse"](prefix)+word
        data = root_test(x, p, total)
        u, v, shear, z, wedge = data
        for i, k in powers:
            u = length["act"](u, shear, i, k)
        assert length["wedge"](u, v, shear) == wedge
        bound = length_bound(x, p)
        assert bound["reduced length bound"] >= len(powers)
        labels = "".join("AB"[i] for i, k in powers)
        terms = equation(x, p, total, labels)
        poly = {}
        for slope, f in terms.items():
            tl["add_shift"](poly, f, sum(i*k for i, (_, k) in zip(slope, powers)))
        assert not poly
    print("Cayley-Hamilton, cubic shear coordinates, length and two-channel equations passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--step", type=int, default=2)
    parser.add_argument("--solve", action="store_true", help="solve both templates (exponential in bound)")
    parser.add_argument("word", type=json.loads, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.step < 2 or not isinstance(args.word, list) or not all(
            type(i) is int and 1 <= abs(i) <= 3 for i in args.word):
        parser.error("use a step >= 2 and a list of signed indices on four strands")
    try:
        result = length_bound(args.word, args.step)
    except ValueError as err:
        parser.error(str(err))
    if args.solve:
        result["Jones-one lattices"] = all_words(args.word, args.step, result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
