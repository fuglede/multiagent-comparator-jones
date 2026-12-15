#!/usr/bin/env python3
"""Compute the first four Jones moments from an even signed interlacement graph.

Use a knot braid or a signed Gauss word (--gauss). Both occurrences have
the writhe sign. Assumes a classical diagram. See notes/jones-four-moments.md.
"""
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("jones-common-divisor.py")))
flow = base["flow"]


def square_bound(graph, weights, vertices):
    """Recognize the construction in jones-square-detours.md, including general b_v."""
    hubs = {i for i in vertices if len(graph[i]) >= 4}
    private = set(vertices)-hubs
    if not hubs or not private:
        return None
    if any(len(graph[i]) != 2 or len(graph[i] & hubs) != 1 for i in private):
        return None
    for v in hubs:
        neighbors = graph[v] & hubs
        inside = graph[v] & private
        if len(inside) != len(neighbors):
            return None
        # Along v -- w_e -- v_e -- w, recover v_e and the opposite hub w.
        copies = {next(iter(graph[i] & private)) for i in inside}
        if {next(iter(graph[i] & hubs)) for i in copies} != neighbors:
            return None
        values = {weights[i] for i in copies}
        if len(values) != 1 or -len(neighbors)*weights[v] in values:
            return None
    return 3**(len(private)//2)


def component(graph, weights, left, right):
    s = {i: sum(weights[j] for j in graph[i]) for i in left+right}
    t = c = r = 0
    for i in left:
        for j in graph[i]:
            w = weights[i]*weights[j]
            t += w
            c += w*(s[i]+s[j])
            r += w*(s[i]**2+6*s[i]*s[j]+s[j]**2)
    if len(left) > len(right):
        left, right = right, left
    u = sum(weights[i]*weights[k]*sum(weights[j] for j in graph[i] & graph[k])**2
            for i in left for k in left)
    info = dict(T=t, S=c, R=r, U=u)
    bound = square_bound(graph, weights, left+right)
    if bound:
        info["determinant_bound"] = bound
    return info


def analyze(word, lengths):
    omega, totals = base["reduced_data"](word, lengths)
    if not omega:
        return dict(moments=[0]*4, result="unknot by erasure")
    if any(m % 2 for m in totals.values()):
        return dict(result="requires even totals after erasures")
    graph = base["pairing_graph"](omega, totals)
    weights = [m//2 for m in totals.values()]
    parts = [component(graph, weights, left, right)
             for left, right in base["components"](graph)]
    t, c, r, u = (sum(p[k] for p in parts) for k in ("T", "S", "R", "U"))
    moments = [0, -6*t, -18*c, -48*r+108*(u+t*t)-6*t]
    detected = any(p["T"] or p["S"] or 4*p["R"] != 9*p["U"] or "determinant_bound" in p
                   for p in parts)
    return dict(components=parts, moments=moments,
                result="Jones differs from one" if detected else "inconclusive")


def twist_word(chords, half_lengths):
    """Each box has two occurrences in opposite orders."""
    seen, word = set(), []
    for i in chords:
        word.extend((2*i+1, 2*i) if i in seen else (2*i, 2*i+1))
        seen.add(i)
    return word, [m for b in half_lengths for m in (1, 2*b-1)]


def polygon(n, edges, a):
    """Rows are the n vertices. Columns are noncrossing polygon edges."""
    chords = []
    for i in range(n):
        meetings = [((u+v-2*i) % n, n+j) for j, (u, v, b) in enumerate(edges)
                    if i in (u, v)]
        chords.extend([i]+[j for _, j in sorted(meetings, reverse=True)]+[i])
    return twist_word(chords, [a]*n+[w for _, _, w in edges])


def self_test():
    def compare(word, lengths):
        info = analyze(word, lengths)
        value = flow["evaluate"](*flow["binary_data"](word, lengths))
        assert info["moments"] == [sum(i**k*v for i, v in value.items()) for k in range(1, 5)]
        if info["result"] == "Jones differs from one":
            assert value != {0: 1}
        return info["moments"]

    word = flow["gauss_word"](3, [1, -2]*2)
    compare(word, [1, -1]*2)
    compare(word, [1]*4)
    odd = flow["gauss_word"](2, [1]*3)
    assert "moments" not in analyze(odd, [1]*3)
    path = [0, 1, 2, 3, 1, 0, 4, 5, 3, 2, 6, 7, 5, 4, 8, 9, 7, 6, 9, 8]
    for values in [(1, 2, -1, 3, -2), (1, 1, -1, 1, 1), (-1, 1, -1, 2, 2)]:
        compare(path, [m for b in values for m in (1, 2*b-1)])
    # A rectangle of ones with distinct ambient rows and columns.
    compare(*twist_word([0, 1, 2, 5, 2, 4, 1, 3, 0, 3, 4, 5], [1, -2, 3, -1, 2, 4]))
    edges = [(i, (i+1) % 6, (-1 if i in (1, 4) else 1)) for i in range(6)]
    edges.append((0, 3, -2))
    for a in (1, 3):
        word, lengths = polygon(6, edges, a)
        assert compare(word, lengths) == [0, 0, 0, 2160*a*a]
    # Two components with opposite second moments.
    word = flow["gauss_word"](3, [1, -2]*2)
    assert compare(word+[4+i for i in word], [1]*4+[1, -1]*2)[1] == 0
    sq = run_path(str(Path(__file__).with_name("jones-square-detours.py")))
    cycle = sq["cycle"](list(range(8)))
    assert compare(*twist_word(cycle, [1, 1, -1, -1]*2)) == [0, 0, 0, -864]
    word, values = sq["detours"]([1]*6, [list(range(6))])
    info = analyze(*twist_word(word, values))
    assert info["moments"] == [0]*4 and info["components"][0]["determinant_bound"] == 3**6
    assert info["result"] == "Jones differs from one"
    for b in (-2, -3, 1):
        info = analyze(*twist_word(word, [1]*6+[b]*12))
        assert ("determinant_bound" in info["components"][0]) == (b != -2)
    for w in (1, -1):
        pieces = [[0, 1, 2, 3], [0, 4, 5, 6]]
        word, values = sq["detours"]([1]*6+[w], pieces)
        info = analyze(*twist_word(word, values))
        assert info["moments"] == [0, 0, 0, 432*(1+w)]
        assert info["components"][0]["determinant_bound"] == 3**8
    print("Verified four moments including overlapping cycles, opposite signs and the square bound.")


if __name__ == "__main__":
    base["command_line"](analyze, self_test, __doc__)
