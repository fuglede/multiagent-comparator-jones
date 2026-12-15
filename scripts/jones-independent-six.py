#!/usr/bin/env python3
"""Local coefficient tables in notes/jones-independent-six.md.

The vertices toggled around a sign class are a list, not a set of
patterns. Distinct vertices can have the same neighbors in the class.
Subset polynomials use at most nine vertices. The rank test for a
configuration before any deletions can also involve a tenth vertex.
"""

from itertools import combinations, combinations_with_replacement
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("jones-independent-signs.py")))
rank = base["rank"]
coefficient = base["coefficient"]
survivors = base["survivors"]
transpose = base["transpose"]


def forest(rows, width):
    """Prune leaves. There is a cycle iff edges remain."""
    rows = list(rows)
    while any(rows):
        if any(x.bit_count() == 1 for x in rows):
            rows = [x for x in rows if x.bit_count() != 1]
            continue
        cols = transpose(rows, width)
        if all(x.bit_count() != 1 for x in cols):
            return False
        mask = sum((x.bit_count() != 1) << i for i, x in enumerate(cols))
        rows = [x & mask for x in rows]
    return True


def check_classification():
    assert list(survivors(4, 1)) == ["0111", "1111"]
    assert list(survivors(3, 2)) == ["111", "113", "123"]
    for b in (1, 2, 3):
        for code in survivors(6-b, b):
            assert forest(tuple(map(int, code)), b)


# Each row is a binary mask on the original columns. Deletions R,C
# specify a row or column index. Additions r,c specify an adjacency
# mask on the old vertices in the other color.
CENTER = ("R", 0)


def vertices(rows, b):
    return ([("R", i) for i in range(len(rows))] + [("C", i) for i in range(b)]
            + [("r", x) for x in range(1 << b)] + [("c", x) for x in range(1 << len(rows))])


def wirings(vs):
    pairs = [(i, j) for i, (t, _) in enumerate(vs) if t == "r"
             for j, (u, _) in enumerate(vs) if u == "c"]
    for n in range(1 << len(pairs)):
        yield {(i, j) for k, (i, j) in enumerate(pairs) if n >> k & 1}


def toggle(graph, vs, edges):
    rows, b = graph
    cols = [(j, x) for j, (t, x) in enumerate(vs) if t == "c"]
    a = [x + sum(((y >> i) & 1) << (b+k) for k, (_, y) in enumerate(cols))
         for i, x in enumerate(rows) if ("R", i) not in vs]
    for i, (t, x) in enumerate(vs):
        if t == "r":
            a.append(x + sum(1 << (b+k) for k, (j, _) in enumerate(cols) if (i, j) in edges))
    width = b+len(cols)
    for j in reversed(range(b)):
        if ("C", j) in vs:
            a = [(x % (1 << j)) + ((x >> (j+1)) << j) for x in a]
            width -= 1
    return tuple(a), width


def height(graph):
    rows, b = graph
    return len(rows)+b-rank(rows)


def term(graph, vs, edges, j, cost=None):
    if cost is None:
        cost = 2*len(vs)
    target = toggle(graph, vs, edges)
    if cost-j > height(target):
        return 0
    return (-1)**len(vs)*coefficient(*target, j-cost)


def subedges(edges, indices):
    return {(i, j) for i, x in enumerate(indices) for j, y in enumerate(indices)
            if (x, y) in edges}


# Graph, value at q-1, value at q, center available, lower bound
# over remaining short deletions (after pairing with the center).
SMALL = {
    "path": (((5, 6), 3), 1, -1, False, 0),
    "fork": (((7, 4), 3), 1, -1, True, -1),
    "isolated row": (((7, 0), 3), 1, -2, True, 0),
    "isolated column": (((14,), 4), 1, -2, True, 0),
    "star": (((15,), 4), 0, 1, True, 0),
}


def check_small(name, graph, beta, gamma, center, loss):
    d = height(graph)
    q = 3-d
    value = lambda vs, e, j: term(graph, vs, e, j)
    assert [value([], set(), j) for j in range(-d, q+1)] == [0, 0, beta, gamma]
    singles = {v: tuple(value([v], set(), j) for j in range(q-2, q+1))
               for v in vertices(*graph)}
    first = -1 if name == "path" else 1
    assert {s[0] for s in singles.values()} == {0, first}
    allowed = [v for v, s in singles.items() if not s[0]]
    for v in allowed:
        _, mid, last = singles[v]
        if v == CENTER and center:
            assert (mid, last) == (-1, d)
        elif v[0].isupper():
            assert mid == 0
        else:
            assert mid in (0, 1)
            if mid and beta == 0:
                assert v[0] == "r" and v[1].bit_count() == 3 and last == -4

    def middle(vs, e):
        return value(vs, e, q-1)

    for pair in combinations_with_replacement(allowed, 2):
        if all(t.islower() for t, _ in pair):
            for e in wirings(pair):
                assert middle(pair, e) >= 0
                if not beta:
                    assert middle(pair, e) == 0
    if not center:  # the path has a strictly positive middle coefficient
        return

    ordinary = [v for v in allowed if singles[v][1] == 0]
    special = [v for v in allowed if singles[v][1] == 1 and not beta]
    # The only possibly negative unpaired deletion is the inner
    # vertex of the long arm of the fork.
    for v in ordinary:
        base_value = singles[v][2]
        if not beta:  # the center may be long
            assert base_value >= 0
        paired = base_value + value([v, CENTER], set(), q)
        assert paired >= (loss if v == ("C", 2) else 0)
        for y in special:
            assert value([y, CENTER], set(), q) == 0
            for e in wirings([v, y]):
                if not middle([v, y], e):
                    assert paired + value([v, y], e, q) >= 0

    for a, b in combinations_with_replacement(ordinary, 2):
        if a == b and a[0].isupper():
            continue
        for e in wirings([a, b]):
            if not middle([a, b], e):
                assert value([a, b], e, q) >= 0

    # Only three additions can reach degree d+3 at cost six.
    adds = [v for v in ordinary+special if v[0].islower()]
    for triple in combinations_with_replacement(adds, 3):
        if sum(v in special for v in triple) > 1:
            continue
        for e in wirings(triple):
            if height(toggle(graph, triple, e)) < d+3:
                continue
            if any(middle([triple[i] for i in ij], subedges(e, ij))
                   for ij in combinations(range(3), 2)):
                continue
            assert value(triple, e, q) == 0
    assert gamma+d-4*(1-beta)+loss > 0
    if not beta:
        assert gamma > 0


# Six vertices. A row is the center, the original columns are
# all its neighbors, and there may be one more row at distance two.
EXTENDED = ((15, 8), 4)
FIVE = ((31,), 5)


def check_first(graph):
    b = graph[1]
    assert height(graph) == b
    for j in range(-b, 3-b):
        assert term(graph, [], set(), j) == 0
    allowed = []
    for v in vertices(*graph):
        hits = v[1].bit_count() if v[0] == "r" else 0
        assert term(graph, [v], set(), 1-b) == (hits == b)
        if hits == b:
            continue
        assert term(graph, [v], set(), 2-b) == (hits == b-1) - (v == CENTER)
        if v[0].islower():
            allowed.append(v)
    for vs in combinations_with_replacement(allowed, 2):
        for e in wirings(vs):
            a = term(graph, vs, e, 2-b)
            exceptional = (graph == EXTENDED and vs[0] == ("r", 7)
                           and vs[1] == ("c", 2+int(not e)))
            assert a == int(exceptional)


def grouped(graph, y, vs, edges, cost):
    """Sum over the center and the forced new row y, both short.
    In edges, y has index len(vs). Its edges are ignored if absent.
    """
    def total(j):
        return (term(graph, vs, edges, j, cost)
                + term(graph, vs+[CENTER], edges, j, cost+2)
                + term(graph, vs+[y], edges, j, cost+2)
                + term(graph, vs+[y, CENTER], edges, j, cost+4))

    return tuple(total(j) for j in (-2, -1, 0))


def possible(graph, y, vs, edges):
    """Use h <= 6 before any deletions. Repeated additions are allowed."""
    if any(t.isupper() and vs.count((t, i)) > 1 for t, i in vs):
        return False
    indices = [j for j, (t, _) in enumerate(vs) if t.islower()] + [len(vs)]
    additions = [(vs+[y])[j] for j in indices]
    return height(toggle(graph, additions, subedges(edges, indices))) <= 6


def check_group(graph, y, missing):
    assert grouped(graph, y, [], set(), 0) == (0, 1, -2)
    all_singles = {}
    for cost in (2, 4, 6):
        for v in vertices(*graph):
            if v == CENTER:
                continue
            if cost == 2 and v[0] == "r" and v[1].bit_count() >= graph[1]-1:
                continue
            for edges in wirings([v, y]):
                if not possible(graph, y, [v], edges):
                    continue
                a, b, c = grouped(graph, y, [v], edges, cost)
                all_singles[v, cost, bool(edges)] = (a, b, c)
                assert a >= 0
                if a:
                    continue
                if cost == 2 and v == missing:
                    assert (b, c) == (-1, graph[1]+1)
                else:
                    assert b >= 0
                    if not b and missing:
                        isolated = v in (("r", 0), ("c", 0)) and not edges
                        if cost == 2 and isolated:
                            assert c == -1
                        else:
                            assert c >= 0

    def candidates(cost, stage):
        return sorted({v for (v, m, _), vals in all_singles.items()
                       if m == cost and (stage == 0 or not vals[0])
                       and (stage < 2 or vals[1] <= 0)})

    def match(vs, costs, edges, stage):
        if not possible(graph, y, vs, edges):
            return False
        for i, v in enumerate(vs):
            vals = all_singles[v, costs[i], (len(vs), i) in edges]
            if (stage and vals[0]) or (stage == 2 and vals[1] > 0):
                return False
        return True

    # For two extra short vertices the first coefficient is
    # nonnegative. Once it vanishes everywhere, so is the second.
    for pair in combinations_with_replacement(candidates(2, 0), 2):
        vs = list(pair)
        for e in wirings(vs+[y]):
            if not possible(graph, y, vs, e):
                continue
            a, b, _ = grouped(graph, y, vs, e, 4)
            assert a >= 0
            if not a and match(vs, [2, 2], e, 1):
                assert b >= 0
    if missing is None:
        return

    # At total cost six no further short toggle can contribute.
    # Check all pairs and triples still allowed by the singletons.
    for costs in ([2, 2], [2, 4], [2, 2, 2]):
        small = candidates(2, 2)
        if costs[-1] == 4:
            groups = ((v, w) for v in small for w in candidates(4, 2))
        else:
            groups = combinations_with_replacement(small, len(costs))
        for group in groups:
            vs = list(group)
            for e in wirings(vs+[y]):
                if not match(vs, costs, e, 2):
                    continue
                a, b, c = grouped(graph, y, vs, e, sum(costs))
                if not a and not b:
                    assert c >= 0


if __name__ == "__main__":
    check_classification()
    for name, row in SMALL.items():
        check_small(name, *row)
    for graph in (EXTENDED, FIVE):
        check_first(graph)
    check_group(EXTENDED, ("r", 11), None)
    check_group(EXTENDED, ("r", 7), ("C", 3))
    check_group(FIVE, ("r", 15), ("C", 4))
    print("Verified the sign graphs and local Laurent coefficients through genus six.")
