#!/usr/bin/env python3
"""Check transitions for large twists on m of 2m ends at a root of unity.

Input the width and a list of intervening boundary words. The endpoint
preparations act on the nested matching I, as input and reflected output.
This checks the nonvanishings, without finding an exponent threshold
or checking knothood. See notes/jones-width-shell.md.
"""

import argparse
from functools import lru_cache
import json
from pathlib import Path
import runpy

tl = runpy.run_path(str(Path(__file__).with_name("jones-power-test.py")))
add_shift = tl["add_shift"]
one = {0: 1}


def divide(f, g):
    """Quotient and remainder by a monic polynomial."""
    q, r, d = {}, f.copy(), max(g)
    while r and max(r) >= d:
        i = max(r)-d
        q[i] = r[i+d]
        add_shift(r, g, i, -q[i])
    return q, r


@lru_cache(None)
def cyclotomic(n):
    f = {n: 1, 0: -1}
    for i in range(1, n):
        if n % i == 0:
            f, r = divide(f, cyclotomic(i))
            assert not r
    return f


class Cut:
    def __init__(self, m):
        self.m = m
        self.order = m if m % 2 else 2*m
        self.full = tuple(range(1, m))*m
        # The nested matching is the only one with m through arcs.
        self.identity = tuple(range(2*m-1, -1, -1))
        self.start = {self.identity: one}

    def residue(self, f):
        r = {}
        for i, c in f.items():
            add_shift(r, one, i % self.order, c)
        return divide(r, cyclotomic(self.order))[1]

    def act(self, v, word, exact=False):
        for letter in word:
            out = {}
            i, sign = abs(letter)-1, 1 if letter > 0 else -1
            for state, f in v.items():
                dest = tl["cap"](state, i)
                if dest == state:
                    add_shift(out.setdefault(state, {}), f, 2*sign, -1)
                else:
                    add_shift(out.setdefault(state, {}), f)
                    add_shift(out.setdefault(dest, {}), f, sign)
            if not exact:
                out = {s: self.residue(f) for s, f in out.items()}
            v = {s: f for s, f in out.items() if f}
        return v

    def multiple(self):
        # I - F^m I represents m times the residue vector.
        v = self.act(self.start, self.full*self.m)
        out = {s: {i: -c for i, c in f.items()} for s, f in v.items()}
        add_shift(out.setdefault(self.identity, {}), one)
        assert not out.pop(self.identity)
        return out

    def report(self, left, right, words):
        w = self.multiple()
        ends = [self.act(self.start, g).get(self.identity, {}) for g in (left, right)]
        transitions = [self.act(w, g).get(self.identity, {}) for g in words]
        return {"order of q": self.order, "through coefficients": ends,
                "scaled transitions": transitions, "nonvanishing": all(ends+transitions)}

    def closure(self, v):
        """Close against I, without orientation phases, for the jet tests."""
        result = {}
        for state, f in v.items():
            left, loops = set(range(2*self.m)), 0
            while left:
                i = min(left)
                while i in left:
                    left.remove(i)
                    left.remove(state[i])
                    i = self.identity[state[i]]
                loops += 1
            for _ in range(loops-1):
                g = {}
                add_shift(g, f, -1, -1)
                add_shift(g, f, 1, -1)
                f = g
            add_shift(result, f)
        return result

    def jet(self, k):
        # At a radical input the change in the paired first derivative
        # from k to k+m only sees the straight coefficient.
        x = self.act(self.multiple(), (self.m,))
        assert x[self.identity] and not self.residue(self.closure(x))
        power = self.full*k if k > 0 else tl["inverse"](self.full)*(-k)
        y = self.act(x, power, exact=True)
        z = self.act(y, self.full*self.m, exact=True)
        f = self.closure(z)
        add_shift(f, self.closure(y), 0, -1)
        assert not self.residue(f)
        derivative = {i: i*c for i, c in f.items() if i}
        check = {}
        for shift in (-1, 1):
            add_shift(check, derivative, shift)
        add_shift(check, x[self.identity], 0, 2*self.m**2)
        assert not self.residue(check)


def self_test():
    for m in (3, 4, 5):
        cut = Cut(m)
        w = cut.multiple()
        assert w and not cut.residue(cut.closure(w))
        state = tl["cap"](cut.identity, 0)
        assert cut.act({state: one}, cut.full*m) == {state: one}
        assert cut.report((), (), [(m,), (-m,)])["nonvanishing"]
        assert not cut.report((), (), [(1,)])["nonvanishing"]
        cut.jet(-1)
        cut.jet(2)
    print("Widths 3, 4, 5 passed the twist residue, cap and paired derivative tests.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--left", type=json.loads, default=[])
    parser.add_argument("--right", type=json.loads, default=[])
    parser.add_argument("m", type=int, nargs="?")
    parser.add_argument("words", type=json.loads, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if not args.m or args.m < 3 or not isinstance(args.words, list) or not args.words:
        parser.error("give a width at least three and a nonempty list of words")
    for g in [args.left, args.right]+args.words:
        if not isinstance(g, list) or not all(type(i) is int and 1 <= abs(i) < 2*args.m for i in g):
            parser.error("use signed generators on the 2m ends")
    print(json.dumps(Cut(args.m).report(args.left, args.right, args.words), indent=2))


if __name__ == "__main__":
    main()
