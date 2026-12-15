#!/usr/bin/env python3
"""Check the smoothing count of notes/jones-positive-comparison.md.

Use a knot braid or --gauss and crossing names with positive writhe.
For mixed signs use jones-sparse-negative.py for the cycle rank bound.
"""
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path

sparse = run_path(str(Path(__file__).with_name("jones-sparse-negative.py")))
two, flow = sparse["two"], sparse["flow"]


def triples(vertices, ns, out):
    total = 0
    for i in vertices:
        for j, k in combinations(ns[i] & vertices, 2):
            if k in ns[j]:
                total += int(i < min(j, k))
            else:
                total += int((j in out[i]) == (k in out[i]))
    return total


def smoothing(w, component, ns, out, over):
    """Terms of (7) for any w in a connected graph with an edge."""
    K = ns[w]
    J = component-K-{w}
    plus = out[w]
    minus = K-plus
    d = len(plus)
    assert d == len(minus)
    aligned = {i: (ns[i]-out[i] if i in plus else out[i])-{w} for i in K}
    opposite = {i: ns[i]-aligned[i]-{w} for i in K}
    u = {i: len(aligned[i] & K) for i in K}
    v = {i: len(opposite[i] & K) for i in K}
    M = sum(len(ns[i] & minus) for i in plus)
    U = sum(len(ns[i] & K) for i in K)//2-M
    T = triples(K, ns, out)
    assert T >= sum(comb(len(ns[i] & (minus if i in plus else plus)), 2) for i in K)
    base = 2*d*(d-3)+2*U-4*M+2*T
    assert base >= 2*d*(d-5)+2*U
    degree = extra = 0
    for i in K:
        h = len(out[i])
        p, q = len(aligned[i] & J), len(opposite[i] & J)
        assert h == p+1+u[i] == q+v[i]
        degree += p*(h-2)+q*(h-3)
    for j in J:
        S = K & ns[j]
        if not S:
            continue
        t = len(plus & S)
        assert len(minus & S) == t
        side = aligned if j in aligned[min(S)] else opposite
        assert all(j in side[i] for i in S)
        count = (t*(t-1)+sum(len(ns[i] & minus & S) for i in plus & S)
                 +sum(len((side[i] & K)-S) for i in S))
        e = 2*count-sum(len(side[i] & K) for i in S)
        assert e >= 0
        extra += e
    outside = 0
    for block in sparse["components"](J, ns):
        if len(block) == 1:
            continue
        F = 0
        for i in K:
            S = block & ns[i]
            cut = sum(len(ns[j] & (block-S)) for j in S)
            opposed = sum(len(out[j] & (S-out[i])) for j in S & out[i])
            assert cut % 2 == 0
            F += cut//2+2*opposed
        assert F >= 4 and F % 2 == 0
        outside += F

    def difference(vertices):
        E = sum(len(out[i] & vertices) for i in vertices)
        mixed = sum(over[i] != over[j] for i in vertices for j in out[i] & vertices)
        return E+triples(vertices, ns, out)-4*mixed

    value = base+degree+extra
    assert value == 2*(difference(component)-difference(J)-outside)
    if d >= 2 and all(len(out[i]) >= d for i in K):
        assert value > -16
    return dict(crossing=w+1, neighbors=len(K), base=base, degree_term=degree,
                extra=extra, outside=outside, doubled_difference=value)


def analyze(word, signs):
    if any(s != 1 for s in signs):
        raise ValueError("use a positive diagram or mirror an all-negative one")
    ns, out, over = two["directed"](word, signs)
    blocks = [c for c in sparse["components"](range(len(signs)), ns) if len(c) > 1]
    result = two["analyze"](word, signs)
    lower = 8*result["v2"]-4*len(blocks)
    assert result["v3"] >= lower and result["v3"] % 4 == 0
    terms = [smoothing(min(c, key=lambda x: (len(out[x]), x)), c, ns, out, over)
             for c in blocks]
    return dict(result, components=len(blocks), lower_bound=lower,
                excess=result["v3"]-lower, smoothings=terms)


def doubled_path(r):
    path = [0]+[x for i in range(1, r) for x in (i, i-1)]+[r-1]
    return sparse["expand"](path, [0]*r, [0]*r)


def self_test():
    def compare(word, signs, poly=None):
        data = analyze(word, signs)
        ns, out, over = two["directed"](word, signs)
        for block in sparse["components"](range(len(signs)), ns):
            for w in block:
                if ns[w]:
                    smoothing(w, block, ns, out, over)
        if poly is None:
            poly = flow["evaluate"](*flow["binary_data"](word, signs))
        assert -6*data["v2"] == sum(j*j*v for j, v in poly.items())
        assert -9*data["v3"] == sum(j**3*v for j, v in poly.items())
        return data

    for r in (2, 3, 5, 8):
        data = compare(*doubled_path(r))
        assert data["v2"] == r-1 and data["excess"] == 0
    for width, braid in [(2, [1]*5), (2, [1]*9), (3, [1, 2]*4),
                         (3, [1, 2]*7), (4, [1, 2, 3]*5), (3, [1]*3+[2]*5)]:
        compare(flow["gauss_word"](width, braid), [1]*len(braid), flow["direct"](width, braid))
    # Connected with no twins, all degrees four.
    example = [0, 3, 1, 4, 2, 5, 3, 6, 4, 7, 5, 0, 6, 1, 7, 2]
    data = compare(example, [1]*8)
    assert (data["v2"], data["v3"]) == (5, 40)
    print("Verified the smoothing identity at every crossing of the test diagrams and the sharp family.")


if __name__ == "__main__":
    two["one"]["command_line"](analyze, self_test, __doc__)
