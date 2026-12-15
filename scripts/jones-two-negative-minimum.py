#!/usr/bin/env python3
"""Compute the second and third Jones invariants on a classical knot diagram.

Use a braid width and signed generators or --gauss and crossing names with
the writhe sign on both visits. See notes/jones-two-negative-minimum.md.
"""
from itertools import combinations, permutations
from math import comb
from pathlib import Path
from runpy import run_path

one = run_path(str(Path(__file__).with_name("jones-one-negative-class.py")))
flow = one["flow"]


def directed(word, signs):
    """Orient interlacement edges from a checkerboard state, up to reversal."""
    n = len(signs)
    if sorted(word) != [i for i in range(n) for _ in range(2)]:
        raise ValueError("use consecutive names, each appearing twice")
    rows = flow["interlacement"](word)
    neighbors = [{j for j in range(n) if row >> j & 1} for row in rows]
    if any(len(ns) % 2 for ns in neighbors):
        raise ValueError("odd interlacement degree")
    # Recover the diagonal from B^2=B. Each component may be complemented.
    colors = {}
    for i in range(n):
        if i in colors:
            continue
        colors[i] = 0
        stack = [i]
        while stack:
            j = stack.pop()
            for k in neighbors[j]:
                bit = 1 ^ colors[j] ^ ((rows[j] & rows[k]).bit_count() % 2)
                if k not in colors:
                    colors[k] = bit
                    stack.append(k)
                elif colors[k] != bit:
                    raise ValueError("inconsistent checkerboard bits")
    for i, j in combinations(range(n), 2):
        if j not in neighbors[i] and (rows[i] & rows[j]).bit_count() % 2:
            raise ValueError("odd common degree at a nonedge")
    first = [word.index(i) for i in range(n)]
    over = [s*(-1)**(first[i]+colors[i]) for i, s in enumerate(signs)]
    out = [{j for j in ns if (first[j] > first[i]) == (over[i] == over[j])}
           for i, ns in enumerate(neighbors)]
    for ns, outgoing in zip(neighbors, out):
        if sum(signs[i] for i in ns) != 2*sum(signs[i] for i in outgoing):
            raise ValueError("signed degree balance failed")
    return neighbors, out, over


def analyze(word, signs):
    neighbors, out, over = directed(word, signs)
    pos = {i for i, s in enumerate(signs) if s > 0}
    neg = sorted(set(range(len(signs)))-pos)
    edges = {(i, j) for i, js in enumerate(out) for j in js}
    twice = sum(signs[i]*signs[j] for i, j in edges if over[i] != over[j])
    assert twice % 2 == 0
    # Fiedler's edge, triangle and fork terms.
    v3 = sum((signs[i]+signs[j])//2 for i, j in edges)
    triples = set()
    for i, ns in enumerate(neighbors):
        for j, k in combinations(sorted(ns), 2):
            if k in neighbors[j]:
                if i < j:
                    triples.add((i, j, k))
            elif (j in out[i]) == (k in out[i]):
                triples.add(tuple(sorted((i, j, k))))
    v3 += sum(signs[i]*signs[j]*signs[k] for i, j, k in triples)
    info = dict(crossings=len(signs), negatives=len(neg), v2=twice//2, v3=v3)
    if len(neg) == 2 and len(pos) % 2 == 0 and len(pos) >= 4:
        x, y = neg
        p = len(pos)
        pp = {(i, j) for i, j in edges if i in pos and j in pos}
        T = sum(set(t) <= pos for t in triples)
        H = sum(x in t and y in t for t in triples)
        r = int(y in neighbors[x])

        def covered(z):
            ns = neighbors[z] & pos
            a = len(out[z] & pos)
            lost = comb(a, 2)+comb(len(ns)-a, 2)
            result = set()
            for i, j in pp:
                if i in ns and j in ns:
                    use = (i in out[z]) != (j in out[z])
                elif i in ns or j in ns:
                    use = tuple(sorted((i, j, z))) in triples
                else:
                    use = False
                if use:
                    result.add((i, j))
            return result, lost

        X, a = covered(x)
        Y, b = covered(y)
        R, U = X & Y, pp-X-Y
        assert T+len(U)-len(R)-r+H-a-b == v3
        assert len(pp)-T <= p
        if any(neighbors[z] == pos for z in neg):
            assert sum(comb(sum(i in e for e in R), 2) for i in pos) <= T
            assert len(R)-T <= p//2
        minimum = p-p*p//2
        assert v3 >= minimum
        info.update(T=T, H=H, doubly_covered=len(R), uncovered=len(U),
                    minimum=minimum, excess=v3-minimum)
        if v3 == minimum:
            assert neighbors[x] == neighbors[y] == pos
            i, j = [k for k, name in enumerate(word) if name == x]
            order = word[i+1:j]
            if y in order:
                order = word[j+1:]+word[:i]
            assert set(order) == pos
            parts = []
            while order:
                block = (neighbors[order[0]] & pos) | {order[0]}
                size = len(block)
                assert size in (1, 3) and set(order[:size]) == block
                assert all((neighbors[i] & pos) == block-{i} for i in block)
                parts.append(size)
                order = order[size:]
            info["pretzel"] = parts+[2]
    return dict(info, result="Jones differs from one" if twice or v3 else "inconclusive")


def pretzel(parts):
    k = sum(parts)
    blocks = []
    i = 0
    for a in parts:
        blocks.append(list(range(i, i+a)))
        i += a
    return [k]+sum(blocks, [])+[k, k+1]+sum(blocks[::-1], [])+[k+1], [1]*k+[-1, -1]


def self_test():
    def compare(word, signs, poly=None):
        data = analyze(word, signs)
        if poly is None:
            poly = flow["evaluate"](*flow["binary_data"](word, signs))
        assert -6*data["v2"] == sum(j*j*v for j, v in poly.items())
        assert -9*data["v3"] == sum(j**3*v for j, v in poly.items())
        return data

    for parts in [[1, 1, 1, 1], [3, 1], [3, 3], [3, 1, 3, 1]]:
        data = compare(*pretzel(parts))
        assert data["pretzel"] == parts+[2] and data["excess"] == 0
    assert compare(*pretzel([5, 1]))["excess"] > 0
    for width, braid in [(2, [1]*3), (3, [1, -2]*2), (3, [1, 2]*4),
                         (3, [1, -2, 1, 2, -1, 2, 1, 2]),
                         (5, [1, 2, 1, -3, -2, 4, -3, 4])]:
        word = flow["gauss_word"](width, braid)
        signs = [1 if i > 0 else -1 for i in braid]
        compare(word, signs, flow["direct"](width, braid))

    # Six crossings only. Each name occurs in an even and an odd position.
    # This includes all basepoints and checks the four-positive-vertex cases.
    total = sharp = 0
    for odd in permutations(range(6)):
        word = [i for pair in zip(range(6), odd) for i in pair]
        try:
            directed(word, [1]*6)
        except ValueError:
            continue
        for neg in combinations(range(6), 2):
            signs = [-1 if i in neg else 1 for i in range(6)]
            data = analyze(word, signs)
            total += 1
            if data["excess"] == 0:
                sharp += 1
                compare(word, signs)
    assert (total, sharp) == (8880, 18)
    print("Verified Jones sums, braid closures and the six-crossing cases.")


if __name__ == "__main__":
    one["command_line"](analyze, self_test, __doc__)
