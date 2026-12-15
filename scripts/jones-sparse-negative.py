#!/usr/bin/env python3
"""Check the derivative bounds for a classical diagram with sparse negatives.

Use a braid width and signed generators or --gauss and crossing names with
the writhe sign on both visits. See notes/jones-sparse-negative.md.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

two = run_path(str(Path(__file__).with_name("jones-two-negative-minimum.py")))
flow = two["flow"]


def components(vertices, ns):
    rest = set(vertices)
    while rest:
        seen = {rest.pop()}
        stack = list(seen)
        while stack:
            new = rest & ns[stack.pop()]
            rest -= new
            seen |= new
            stack.extend(new)
        yield seen


def analyze(word, signs):
    ns, out, over = two["directed"](word, signs)
    pos = {i for i, s in enumerate(signs) if s > 0}
    neg = set(range(len(signs)))-pos
    if any(len(ns[i]) != 2 or not ns[i] <= pos for i in neg):
        raise ValueError("each negative crossing must meet exactly two positives and no negatives")
    counts = Counter(tuple(sorted(ns[i])) for i in neg)
    pairs = sorted(counts)
    J = pos.difference(*pairs)
    assert len(pos)-len(J) == 2*len(pairs)
    G = [{j for j, (v, _) in enumerate(pairs) if v in ns[u]} for u, _ in pairs]
    edges = [(i, j) for i, js in enumerate(G) for j in js if i < j]
    m = len(edges)
    t = sum(k > j for i, j in edges for k in G[i] & G[j])
    D = [counts[u, v]-len(ns[u] & pos) for u, v in pairs]
    assert all(d % 2 == 0 for d in D)
    # Restrict the directions, since J need not be a plane word.
    mixed = sum(over[u] != over[v] for u in J for v in J & out[u])
    third = sum(len(out[u] & J) for u in J)
    for i in J:
        assert len(ns[i] & J) == 2*len(out[i] & J)
        for j, k in combinations(ns[i] & J, 2):
            if k in ns[j]:
                third += int(i < min(j, k))
            else:
                third += int((j in out[i]) == (k in out[i]))
    assert third >= 2*mixed
    if third == 2*mixed:
        for comp in components(J, ns):
            assert len(comp) == 1 or (len(comp) in (3, 4)
                                      and all(len(ns[i] & J) == 2 for i in comp))

    values = two["analyze"](word, signs)
    v2, v3 = values["v2"], values["v3"]
    assert 2*v2 == mixed-sum(D)-2*m
    slack = v3-4*v2+4*t-(third-2*mixed)-sum(d*(d+2)//2 for d in D)
    assert slack >= 0
    # Equation (10) of jones-sparse-triangle.md. Each incidence with
    # a nontrivial component of J costs at least four missed triples.
    seen = {j: {i for i, (u, _) in enumerate(pairs) if u in ns[j]} for j in J}
    missing = sum(v not in G[u] for js in seen.values() for u, v in combinations(js, 2))
    variation = []
    outside_blocks = 0
    for comp in components(J, ns):
        if len(comp) == 1:
            continue
        outside_blocks += 1
        for i in set().union(*(seen[j] for j in comp)):
            u, _ = pairs[i]
            mark = {j: (1 if j in out[u] else -1) if i in seen[j] else 0 for j in comp}
            weight = sum(abs(mark[j]-mark[k]) for j in comp for k in out[j] & comp)
            assert weight >= 4
            variation.append(weight)
    assert 2*missing+sum(variation) == slack
    # Sum (10) of jones-positive-comparison.md over connected summands.
    # An outside component having no incidence is a summand by itself.
    blocks = sum(len(c) > 1 for c in components(pos | neg, ns))
    graph_blocks = sum(1 for _ in components(range(len(G)), G))
    rank = m-len(G)+graph_blocks
    x = [-d//2 for d in D]
    cost = sum((k-1)*(k-2)//2 for k in x)
    positive = third-4*mixed+4*outside_blocks
    join = 4*(len(variation)-outside_blocks-graph_blocks+blocks)+2*missing
    assert positive >= 0 and join >= 0
    bound = 8*v2+4*(rank-t-blocks+cost)
    assert v3-bound == positive+sum(w-4 for w in variation)+join >= 0
    data = dict(v2=v2, v3=v3, negative_lengths=[counts[p] for p in pairs],
                pairs=[[u+1, v+1] for u, v in pairs], edges=edges, triangles=t,
                components=blocks, cycle_rank=rank, length_cost=cost, v3_lower_bound=bound,
                D=D, positive_gap=third-2*mixed, missed_triples=slack,
                outside_nonedges=missing, component_variations=sorted(variation),
                result=values["result"])
    if t or v2 or v3:
        return data
    assert all(d in (-2, 0) for d in D) and not slack
    if not m:
        assert not any(D) and not third
        assert all(not ns[j] or tuple(sorted(ns[j])) in counts for j in J)
        return dict(data, result="unknot by erasure")
    if len(list(components(pos | neg, ns))) == 1 and all(
            tuple(sorted(ns[j])) not in counts for j in J):
        assert D.count(-2) == m and m in (len(G)-1, len(G))
        assert not third
        decoration = Counter(tuple(sorted(seen[j])) for j in J)
        assert set(decoration) <= set(edges)
        data.update(shape="tree" if m < len(G) else "unicyclic",
                    edge_lengths=[decoration[e] for e in edges])
    return data


def expand(base, chi, lengths):
    """Replace each marked chord by its pair and its negative neighbors."""
    n = len(chi)
    result = []
    signs = []
    tails = {}
    for i in base:
        if i in tails:
            result.extend(tails[i])
        elif i < n:
            head = len(signs)
            u = head+lengths[i]
            B = list(range(head, u))
            result.extend(B+[u, u+1]+B[::-1])
            signs.extend([-1]*len(B)+[1, 1])
            tails[i] = [u, u+1] if chi[i] else [u+1, u]
        else:
            tails[i] = [len(signs)]
            result.extend(tails[i])
            signs.append(1)
    return result, signs


def self_test():
    def compare(word, signs):
        info = analyze(word, signs)
        poly = flow["evaluate"](*flow["binary_data"](word, signs))
        assert -6*info["v2"] == sum(j*j*v for j, v in poly.items())
        assert -9*info["v3"] == sum(j**3*v for j, v in poly.items())
        if info["result"] == "unknot by erasure":
            assert poly == {0: 1}
        return info, poly

    for w, braid in [(2, [1]*3), (2, [1]*5), (3, [1, 2]*4)]:
        data, poly = compare(flow["gauss_word"](w, braid), [1]*len(braid))
        assert poly == flow["direct"](w, braid)
    square = [0, 1, 2, 3, 1, 0, 3, 2]
    data, _ = compare(square, [1]*4)
    assert data["positive_gap"] == 0
    data, _ = compare(*expand([0, 0, 1, 1], [1, 1], [1, 1]))
    assert data["result"] == "unknot by erasure"
    data, _ = compare(*expand([0, 1]*2, [0, 1], [2, 1]))
    assert data["shape"] == "tree"
    data, poly = compare(*expand(square, [0]*4, [2]*4))
    assert data["shape"] == "unicyclic" and poly != {0: 1}
    data, _ = compare(*expand([0, 1, 2, 3]*2, [0]*3, [3]*3))
    assert data["triangles"] == 1 and data["v2"] == 0 and data["v3"] == -4
    assert data["v3_lower_bound"] == -4
    # Two components, one with no pairs.
    data, _ = compare([0, 1, 2]*2+[3, 4, 5]*2, [1]*5+[-1])
    assert data["components"] == 2 and data["v3_lower_bound"] == 4
    print("Verified positive diagrams, erasure, a tree, a cycle and the triangle correction.")


if __name__ == "__main__":
    two["one"]["command_line"](analyze, self_test, __doc__)
