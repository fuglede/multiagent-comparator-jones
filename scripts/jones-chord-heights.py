#!/usr/bin/env python3
"""Verify the chord intervals and classical example in jones-chord-heights.md."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

cycles = run_path(str(Path(__file__).with_name("jones-sparse-cycles.py")))
many = cycles["many"]


def adjacent(word, x, y):
    i = word.index(x)
    return word[i+1:word.index(x, i+1)].count(y) == 1


def direction(word, x, y, z):
    """Does the triangle give x -> y?"""
    w = word[word.index(x):]+word[:word.index(x)]
    assert [a for a in w if a in (x, y, z)] in ([x, y, z]*2, [x, z, y]*2)
    return w.index(y) < w.index(z)


def check_rim(k):
    # Gap 2*i is p_i and 2*i+1 is q_i.
    word = [a for i in range(k) for a in ((i+1) % k, i)]
    short = [{i} if j == 0 else {i, (i+1) % k} for i in range(k) for j in range(2)]
    forward = [set() for _ in range(k)]
    for i, j in combinations(range(2*k), 2):
        w = word[:i]+[k]+word[i:j]+[k]+word[j:]
        seen = {u for u in range(k) if adjacent(w, u, k)}
        assert seen == short[i] ^ short[j]
        edges = [u for u in seen if (u+1) % k in seen]
        hits = [u for u in edges if direction(w, u, (u+1) % k, k)]
        assert hits == [u for u in edges if 2*u+1 in (i, j)]
        if k == 4 and len(seen) == 3:
            assert len(hits) == 1
        if k == 5 and len({u % 3 for u in seen}) < 3:
            for u in hits:
                forward[u].add((i, j))
    if k == 5:
        assert forward[:4] == [{(1, 6), (1, 8), (1, 7)}, {(3, 8)}, {(0, 5)},
                               {(0, 7), (2, 7), (1, 7)}]


def check_intervals(second):
    word = "BbTacAbdBc"+("eT" if second else "Te")+"dAae"
    if second:
        reflected = word.translate(str.maketrans("aebdAB", "eadbBA"))[::-1]
        assert reflected in word*2
    for x, y, z in ("abT", "aBT", "bcA", "cdB"):
        assert direction(word, x, y, z)
    cliques = set()
    central = set()
    by_missing = {}
    locations = {}
    for i, j in combinations(range(len(word)), 2):
        part = word[i:j]
        s = frozenset(x for x in part if part.count(x) == 1)
        if len(s) < 2:
            continue
        missing = [frozenset((x, y)) for x, y in combinations(s, 2)
                   if not adjacent(word, x, y)]
        if len(missing) > 1:
            continue
        locations.setdefault(s, []).append((i, j))
        if not missing:
            cliques.add(s)
        else:
            by_missing.setdefault(missing[0], set()).add(s)
        if len(s & set("ABT")) >= 2:
            central.add(s)
    labels = "ae bT abT aT cA bcA bA dB cdB cB " + ("eT deT dT" if second else "de")
    assert cliques == set(map(frozenset, labels.split()))
    expected = {"bB": ["bBT", "abBT"]}
    expected.update({"dA": ["dAT", "deAT"]} if second else {"cT": ["cBT", "cdBT"]})
    assert central == {frozenset(s) for group in expected.values() for s in group}
    for key, group in expected.items():
        assert by_missing[frozenset(key)] == set(map(frozenset, [key]+group))
    if second:
        assert locations[frozenset("dB")] == [(7, 9)]
        assert locations[frozenset("deT")] == [(10, 13)]


def example():
    # Type II with the supports bBT, bB, cA, dB, deT.
    base = [10, 11, 6, 1, 11, 7, 10, 0, 12, 2, 5, 12,
            1, 13, 3, 6, 13, 2, 14, 4, 7, 3, 14, 5, 0, 4]
    # Two leaves at a and c. Each new edge has three labels.
    for parent, leaf, z in [(0, 8, 15), (2, 9, 18)]:
        k = base.index(parent)
        base[k:k+1] = [z, z+1, z+2, leaf, parent, z+2, z+1, z, leaf]
    return cycles["sparse"]["expand"](base, [0]*10, [9, 6, 10, 6, 5, 7, 9, 10, 1, 1])


def check_classical():
    word, signs = example()
    data = cycles["analyze"](word, signs)
    info, = data["summands"]
    assert len(signs) == 95 and data["erased"] == 0
    assert info["triangles"] == info["cycle_rank"] == 11
    assert info["v2"] == info["v3"] == 0 and info["outside_nonedges"] == 2
    assert (info["fourth"], info["fifth"]) == (450, -900)
    ns = many["graph"](info["edges"], len(info["pairs"]))
    assert many["applies"](ns)
    assert not many["two_trees"]["locally_forest"](ns)
    for k, count in [(4, 10), (5, 1)]:
        assert sum(all(len(ns[v] & set(c)) == 2 for v in c)
                   for c in many["cycles"](ns, k)) == count
    assert many["score"](ns, 60) <= 30-36*10-96*7


if __name__ == "__main__":
    for length in (4, 5, 6):
        check_rim(length)
    for which in (False, True):
        check_intervals(which)
    check_classical()
    print("Verified the rim directions, both support tables and the 95-crossing example.")
